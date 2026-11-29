import SteppingStones.Core

namespace SteppingStones.Multiscale

/- The original square-stamping helpers are private to the two-radius proof.
   Here the cap is a parameter and all six covers share one contact schedule. -/
private def square (d : Nat) (p : Cell) : List Cell :=
  (List.range (2*d+1)).flatMap fun (i : Nat) =>
    (List.range (2*d+1)).map fun (j : Nat) => (p.1-d+i,p.2-d+j)

private theorem mem_square {d a c} (h : Near d a c) : c ∈ square d a := by
  unfold Near at h
  unfold square
  refine List.mem_flatMap.mpr ⟨(c.1-a.1+d).toNat,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨(c.2-a.2+d).toNat,List.mem_range.mpr (by omega),?_⟩
  apply Prod.ext <;> dsimp <;> omega

private theorem sum_append (t b : Board) (c : Cell) :
    neighborSum (t++b) c = neighborSum t c + neighborSum b c := by
  simp [neighborSum,neighbors,List.filter_append]

private abbrev World := List Cell
private def Full (w : World) (r : Nat) (p : Cell) := ∀ q, Near r p q → q ∈ w
private def Ext (w z : World) (cost : Nat) := w ⊆ z ∧ z.length ≤ w.length + cost

private theorem Full.mono {w z r s p} (h : Full w r p) (sub : w ⊆ z) (le : s ≤ r) :
    Full z s p := by
  intro q near
  apply sub; apply h
  unfold Near at *; omega

private def delta (p a : Cell) : Cell := (a.1-p.1,a.2-p.2)
private instance (r : Nat) (a c : Cell) : Decidable (Near r a c) := by unfold Near; infer_instance
private def patch (r : Nat) (refs : List (Cell × Nat)) : List Cell :=
  (square r (0,0)).filter fun q => !(refs.any (fun a => decide (Near a.2 a.1 q)))

private theorem stamp (w : World) (p : Cell) (r : Nat) (refs : List (Cell × Nat))
    (old : ∀ a ∈ refs, Full w a.2 (translate p a.1)) :
    ∃ z, Ext w z (patch r refs).length ∧ Full z r p := by
  refine ⟨w ++ (patch r refs).map (translate p),⟨fun _ h => List.mem_append_left _ h,by simp⟩,?_⟩
  intro q near
  let u := delta p q
  have hu : Near r (0,0) u := by unfold Near at *; dsimp [u,delta]; omega
  by_cases overlap : ∃ a ∈ refs, Near a.2 a.1 u
  · obtain ⟨a,ha,hn⟩ := overlap
    apply List.mem_append_left
    apply old a ha
    unfold Near at *
    dsimp [u,delta,translate] at *
    omega
  · apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨u,List.mem_filter.mpr ⟨mem_square hu,?_⟩,?_⟩
    · simpa [List.any_eq_true] using overlap
    · ext <;> simp [u,delta,translate]

private abbrev Cap := {d : Nat // d ∈ [5,6,7,8,9,10]}
private abbrev sideRadius (s : Cap) := s.val

private def scale (k v : Nat) : Nat :=
  if 1024*v ≤ k then 10 else if 512*v ≤ k then 9 else if 256*v ≤ k then 8 else
  if 128*v ≤ k then 7 else if 64*v ≤ k then 6 else if 32*v ≤ k then 5 else if 16*v ≤ k then 4 else
  if 8*v ≤ k then 3 else if 4*v ≤ k then 2 else if 2*v ≤ k then 1 else 0

private def radius (large : Cap) (k v : Nat) := min (sideRadius large) (scale k v)
private def seedRadius (large : Cap) (k v : Nat) := min (sideRadius large) (radius large k v + 1)

set_option maxHeartbeats 4000000 in
private theorem scale_mono {k u v} (h : u ≤ v) : scale k v ≤ scale k u := by
  unfold scale; split <;> repeat' first | split | omega
private theorem radius_mono (s k) {u v} (h : u ≤ v) : radius s k v ≤ radius s k u :=
  by have := scale_mono (k := k) h; unfold radius; omega
private theorem seedRadius_mono (s k) {u v} (h : u ≤ v) : seedRadius s k v ≤ seedRadius s k u :=
  by have := radius_mono s k h; unfold seedRadius; omega

set_option maxHeartbeats 4000000 in
private theorem scale_full (s : Cap) (k v : Nat) :
    radius s k v = sideRadius s ↔ 2^(sideRadius s)*v ≤ k := by
  obtain ⟨d,hd⟩ := s
  simp at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [radius,sideRadius,scale] <;> repeat' first | split | omega

set_option maxHeartbeats 4000000 in
private theorem radius_half {s k u v} (h : 2*u ≤ v) (hk : v ≤ k) (low : radius s k v < sideRadius s) :
    radius s k v + 1 ≤ radius s k u := by
  have cap : sideRadius s ≤ 10 := by
    have := s.property
    simp at this
    unfold sideRadius
    omega
  unfold radius at *
  unfold scale at *
  repeat' first | omega | split at *

private def zeroCell : Cell := (0,0)
private def seedFee (d r : Nat) := if r=d then 8*d else 12*r+9
private def goodSeed (d r : Nat) (u : Cell) : Bool :=
  decide ((patch (min d (r+1)) [(u,r)]).length ≤ seedFee d r)
private def goodMove (d : Nat) (a b : Cell) : Bool :=
  a == b || decide ((patch d [(a,d),(b,d)]).length ≤ 2*d+1)

set_option maxHeartbeats 0 in
private theorem geometry : [5,6,7,8,9,10].all (fun d =>
    (List.range (d+1)).all (fun r => (square 2 zeroCell).all (goodSeed d r)) &&
    (ring zeroCell).all (fun a => (ring zeroCell).all (goodMove d a))) := by decide +kernel

private theorem shift_back (p a : Cell) : translate p (delta p a) = a := by
  ext <;> simp [translate,delta]
private theorem delta_near {a p r} (h : Near r p a) : Near r zeroCell (delta p a) := by
  dsimp [Near,zeroCell,delta] at *; omega
private theorem delta_ring {a p} (h : MooreAdj a p) : delta p a ∈ ring zeroCell := by
  apply mem_ring
  simp [MooreAdj,zeroCell,delta,Prod.ext_iff] at *
  omega

private theorem installSeed {w : World} {s : Cap} {k v : Nat} {p a : Cell}
    (hn : Near 2 p a) (old : Full w (radius s k v) a) :
    ∃ z, Ext w z (seedFee (sideRadius s) (radius s k v)) ∧ Full z (seedRadius s k v) p := by
  let d := sideRadius s
  let r := radius s k v
  have hr : r ≤ d := Nat.min_le_left .. 
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry d s.property)).1
  have ht := List.all_eq_true.mp (List.all_eq_true.mp test r (List.mem_range.mpr (by omega)))
    (delta p a) (mem_square (delta_near hn))
  have area := of_decide_eq_true ht
  obtain ⟨z,⟨sub,budget⟩,fill⟩ := stamp w p (min d (r+1)) [(delta p a,r)] (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simpa [shift_back] using old)
  exact ⟨z,⟨sub, Nat.le_trans budget (Nat.add_le_add_left area _)⟩,fill⟩

private theorem installMove {w : World} {s : Cap} {p a b : Cell}
    (ha : MooreAdj a p) (hb : MooreAdj b p) (hne : a ≠ b)
    (wa : Full w (sideRadius s) a) (wb : Full w (sideRadius s) b) :
    ∃ z, Ext w z (2*sideRadius s+1) ∧ Full z (sideRadius s) p := by
  let d := sideRadius s
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry d s.property)).2
  have ht := List.all_eq_true.mp (List.all_eq_true.mp test _ (delta_ring ha)) _ (delta_ring hb)
  have ne : delta p a ≠ delta p b := by
    intro eq
    exact hne (by simpa [shift_back] using congrArg (translate p) eq)
  have area : (patch d [(delta p a,d),(delta p b,d)]).length ≤ 2*d+1 := by
    simpa [goodMove,ne] using ht
  obtain ⟨z,⟨sub,budget⟩,fill⟩ := stamp w p d [(delta p a,d),(delta p b,d)] (by
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> simpa [shift_back] using (by assumption : Full w d _))
  exact ⟨z,⟨sub, Nat.le_trans budget (Nat.add_le_add_left area _)⟩,fill⟩


private def unitFee (s : Cap) (k v : Nat) :=
  seedFee (sideRadius s) (radius s k v)

private def earlyFee (v : Nat) := if v ≤ 8 then 529 else 0

private def moveFee (s : Cap) (k v : Nat) :=
  if 2^(sideRadius s)*v ≤ k then 2*sideRadius s+1 else 0

private theorem adjacent_seed_count {o : List Cell} (hn : o.Nodup) (c : Cell) :
    (o.filter (fun p => mooreAdj p c)).length ≤ 8 := by
  have h := hn.filter (fun p => mooreAdj p c)
  apply List.Nodup.length_le_of_subset (l₂ := ring c) h
  intro p hp
  apply mem_ring
  have ha := of_decide_eq_true (List.mem_filter.mp hp).2
  unfold MooreAdj at *; grind [Prod.ext_iff]

private theorem numbered_parent {bs o c v} (hn : o.Nodup) (hv : 8 < v)
    (hl : legal (bs++initial o) v c) : ∃ e ∈ bs, MooreAdj e.1 c := by
  classical
  apply Classical.byContradiction
  intro none
  have empty : neighbors bs c = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    exact none ⟨e,(List.mem_filter.mp he).1,of_decide_eq_true (List.mem_filter.mp he).2⟩
  have eqn := (Bool.and_eq_true_iff.mp hl).2
  have zero : neighborSum bs c = 0 := by simp [neighborSum,empty]
  have ones : neighborSum (initial o) c = (o.filter (fun p => mooreAdj p c)).length := by
    unfold neighborSum neighbors initial
    simp [List.filter_map, List.map_map, Function.comp_def]
    generalize o.filter (fun x => mooreAdj x c) = l
    induction l <;> simp_all [Nat.add_comm]
  simp [sum_append,zero,ones] at eqn
  have := adjacent_seed_count hn c
  omega

private theorem enroll {s : Cap} {k v : Nat} {c : Cell} (ps : List Cell) (w : World)
    (adj : ∀ p ∈ ps, MooreAdj p c)
    (parent : 8 < v → ∃ a, MooreAdj a c ∧ Full w (radius s k v) a) :
    ∃ z, Ext w z (ps.length * unitFee s k v + earlyFee v) ∧ ∀ p ∈ ps, Full z (seedRadius s k v) p := by
  by_cases early : v ≤ 8
  · have size : (square 11 c).length = 529 := by simp [square]; decide
    refine ⟨w ++ square 11 c, ⟨fun _ h => List.mem_append_left _ h, by
      simp [size,earlyFee,early] <;> omega⟩, ?_⟩
    intro p hp q hq
    apply List.mem_append_right
    apply mem_square
    have cap : seedRadius s k v ≤ 10 := by
      have hs := s.property
      simp at hs
      unfold seedRadius sideRadius
      omega
    have near := adj p hp
    unfold Near at *
    unfold MooreAdj at near
    omega
  simp only [earlyFee,early,ite_false,Nat.add_zero]
  induction ps generalizing w with
  | nil => exact ⟨w,⟨fun _ h => h,by simp⟩,by simp⟩
  | cons p ps ih =>
    have one : ∃ z, Ext w z (unitFee s k v) ∧ Full z (seedRadius s k v) p := by
      obtain ⟨a,ha,old⟩ := parent (by omega)
      have near := adj p (by simp)
      have both : Near 2 p a := by unfold MooreAdj at *; unfold Near; omega
      exact installSeed both old
    obtain ⟨z,⟨sub,len⟩,fill⟩ := one
    obtain ⟨w',⟨sub',len'⟩,fills⟩ := ih z (fun a h => adj a (by simp [h])) (by
      intro h
      obtain ⟨a,ha,hw⟩ := parent h
      exact ⟨a,ha,hw.mono sub (by omega)⟩)
    refine ⟨w',⟨fun _ h => sub' (sub h),by simp [Nat.succ_mul]; omega⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact fill.mono sub' (by omega)
    · exact fills _ ha

private theorem paint {s k v bs o c w} (hk : v ≤ k) (hv : 0 < v)
    (hp : prior (bs++initial o) v) (hn : ((bs++initial o).map Prod.fst).Nodup)
    (hl : legal (bs++initial o) v c)
    (number : ∀ e ∈ bs, Full w (radius s k e.2) e.1)
    (seed : ∀ p ∈ o, MooreAdj p c → Full w (seedRadius s k v) p) :
    ∃ z, Ext w z (moveFee s k v) ∧ Full z (radius s k v) c := by
  let r := radius s k v
  have le : r ≤ sideRadius s := Nat.min_le_left .. 
  by_cases low : r = sideRadius s
  · have old {e} (he : e ∈ bs++initial o) (ha : MooreAdj e.1 c) : Full w (sideRadius s) e.1 := by
      have prior' := hp e he
      rcases List.mem_append.mp he with h|h
      · exact (number e h).mono (fun _ h => h) (by have := radius_mono s k (Nat.le_of_lt prior'); omega)
      · obtain ⟨p,hm,rfl⟩ := List.mem_map.mp h
        apply (seed p hm ha).mono (fun _ h => h)
        unfold seedRadius; omega
    have n := two_neighbors_required hv hp hl
    let nb := neighbors (bs++initial o) c
    cases hh : nb with
    | nil => change 2 ≤ nb.length at n; simp [hh] at n
    | cons a t =>
      cases t with
      | nil => change 2 ≤ nb.length at n; simp [hh] at n
      | cons b rest =>
        have uniq : (nb.map Prod.fst).Nodup := hn.sublist (List.filter_sublist.map _)
        have ne : a.1 ≠ b.1 := by
          have fresh := (List.nodup_cons.mp (by simpa [hh] using uniq : (a.1::(b::rest).map Prod.fst).Nodup)).1
          intro eq
          exact fresh (by simp [eq])
        have ma : a ∈ nb := by simp [hh]
        have mb : b ∈ nb := by simp [hh]
        obtain ⟨ha,aa⟩ := List.mem_filter.mp ma
        obtain ⟨hb,ab⟩ := List.mem_filter.mp mb
        have res := installMove (of_decide_eq_true aa) (of_decide_eq_true ab) ne
          (old ha (of_decide_eq_true aa)) (old hb (of_decide_eq_true ab))
        simpa [moveFee,(scale_full s k v).mp low,show radius s k v = _ from low] using res
  · have lt : r < sideRadius s := by omega
    obtain ⟨e,he,ha,half⟩ := half_parent hv hp hl
    refine ⟨w,⟨fun _ h => h,by omega⟩,?_⟩
    intro q hq
    have near : Near (r+1) e.1 q := by
      unfold Near at *; unfold MooreAdj at ha; dsimp [r] at *; omega
    rcases List.mem_append.mp he with he|he
    · exact (number e he).mono (fun _ h => h) (radius_half half hk lt) q near
    · obtain ⟨p,hm,rfl⟩ := List.mem_map.mp he
      apply (seed p hm ha).mono (fun _ h => h) _ q near
      unfold seedRadius; omega

private def freshSeeds (u : List Cell) (c : Cell) := u.filter (fun p => mooreAdj p c)
private def dormant (u : List Cell) (c : Cell) := u.filter (fun p => !(mooreAdj p c))
private def leftOver (u : List Cell) : List Cell → List Cell
  | [] => u
  | c::cs => leftOver (dormant u c) cs
private def bill (s : Cap) (k v : Nat) (u : List Cell) : List Cell → Nat
  | [] => 0
  | c::cs => (freshSeeds u c).length * unitFee s k v + earlyFee v + moveFee s k v +
      bill s k (v+1) (dormant u c) cs

private theorem render_cover {s k v o bs u w} (ms : List Cell)
    (hm : play (bs++initial o) v ms) (hv : 0 < v) (endv : v+ms.length = k+1)
    (hp : prior (bs++initial o) v) (hn : ((bs++initial o).map Prod.fst).Nodup)
    (ho : o.Nodup) (num : ∀ e ∈ bs, Full w (radius s k e.2) e.1)
    (active : ∀ p ∈ o, p ∉ u → Full w (seedRadius s k v) p) :
    bs.length + ms.length + o.length ≤ w.length + bill s k v u ms + (leftOver u ms).length := by
  induction ms generalizing bs v u w with
  | nil =>
    have sub : (bs++initial o).map Prod.fst ⊆ w++u := by
      intro p h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp he with h|h
      · exact List.mem_append_left _ (num e h _ (by simp [Near] <;> omega))
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        by_cases hu : p ∈ u
        · exact List.mem_append_right _ hu
        · exact List.mem_append_left _ (active p hp hu _ (by simp [Near] <;> omega))
    simpa [bill,leftOver,initial] using hn.length_le_of_subset sub
  | cons c cs ih =>
    obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp hm
    have hk : v ≤ k := by simp at endv; omega
    have a := enroll (s := s) (k := k) (v := v) (c := c) (freshSeeds u c) w (by
      intro p h; exact of_decide_eq_true (List.mem_filter.mp h).2) (by
      intro late
      obtain ⟨e,he,ha⟩ := numbered_parent ho late hl
      have hval := hp e (List.mem_append_left _ he)
      exact ⟨e.1,ha,(num e he).mono (fun _ h => h) (radius_mono _ _ (by omega))⟩)
    obtain ⟨z,⟨subZ,lenZ⟩,fresh⟩ := a
    have live (p) (h : p ∈ o) (hu : p ∉ dormant u c) : Full z (seedRadius s k v) p := by
      by_cases pre : p ∈ u
      · apply fresh
        simp [freshSeeds,dormant,pre] at hu ⊢
        exact hu
      · exact (active p h pre).mono subZ (by omega)
    obtain ⟨z',⟨sub',len'⟩,painted⟩ := paint (s := s) hk hv hp hn hl
      (fun e h => (num e h).mono subZ (by omega)) (by
        intro p h ha
        exact live p h (by simp [dormant,mooreAdj,ha]))
    have free : c ∉ (bs++initial o).map Prod.fst := by
      intro hc
      obtain ⟨e,he,eq⟩ := List.mem_map.mp hc
      have yes : (bs++initial o).any (fun e => e.1 == c) := List.any_eq_true.mpr ⟨e,he,beq_iff_eq.mpr eq⟩
      have := (Bool.and_eq_true_iff.mp hl).1
      simp [yes] at this
    have result := ih (bs := (c,v)::bs) (u := dormant u c) (w := z') ht (by omega)
      (by simp at endv; omega) (next_prior hp c) (by
        change (c::(bs++initial o).map Prod.fst).Nodup
        exact List.nodup_cons.mpr ⟨free,hn⟩) (by
          intro e he
          rcases List.mem_cons.mp he with rfl|he
          · exact painted
          · exact (num e he).mono (fun _ h => sub' (subZ h)) (by omega)) (by
          intro p h hu
          exact (live p h hu).mono sub' (seedRadius_mono _ _ (by omega)))
    simp only [List.length_cons,leftOver,bill] at result ⊢
    omega

private theorem split_length (u : List Cell) (c : Cell) :
    (freshSeeds u c).length + (dormant u c).length = u.length := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    cases h : mooreAdj p c <;> simp [freshSeeds,dormant,h] at * <;> omega

/- Subtract the move allowance before combining the contact charges. -/
private def seedBill (s : Cap) (k v : Nat) (u : List Cell) : List Cell → Nat
  | [] => 0
  | c::cs => (freshSeeds u c).length * seedFee s.val (radius s k v) +
      seedBill s k (v+1) (dormant u c) cs

private theorem separate (s : Cap) (k v : Nat) (u ms : List Cell) :
    bill s k v u ms ≤ seedBill s k v u ms + 529*(9-v) +
      (2*s.val+1)*(k/2^s.val+1-v) := by
  induction ms generalizing v u with
  | nil => simp [bill,seedBill]
  | cons c cs ih =>
    have next := ih (v+1) (dormant u c)
    have pos : 0 < 2^s.val := Nat.two_pow_pos _
    have iff' : 2^s.val*v ≤ k ↔ v ≤ k/2^s.val := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pos).symm
    simp only [Nat.add_sub_add_right] at next
    by_cases m : v ≤ k/2^s.val
    · have eq : k/2^s.val+1-v = (k/2^s.val+1-(v+1))+1 := by omega
      by_cases e : v ≤ 8 <;> simp [bill,seedBill,moveFee,sideRadius,unitFee,earlyFee,iff',m,e,eq,
        Nat.mul_add] <;> omega
    · have zero : k/2^s.val-v = 0 := by omega
      simp only [zero,Nat.mul_zero,Nat.add_zero] at next
      by_cases e : v ≤ 8 <;> simp [bill,seedBill,moveFee,sideRadius,unitFee,earlyFee,iff',m,e] <;> omega

private abbrev cap5 : Cap := ⟨5, by decide⟩
private abbrev cap6 : Cap := ⟨6, by decide⟩
private abbrev cap7 : Cap := ⟨7, by decide⟩
private abbrev cap8 : Cap := ⟨8, by decide⟩
private abbrev cap9 : Cap := ⟨9, by decide⟩
private abbrev cap10 : Cap := ⟨10, by decide⟩

private def combined (f : Cap → Nat) :=
  600732*f cap5 +
      309468*f cap6 +
      175644*f cap7 +
      107100*f cap8 +
      69020*f cap9 +
      189805*f cap10

private theorem contactCap (k v : Nat) :
    combined (fun s => seedFee s.val (radius s k v)) ≤ 82750833 := by
  unfold radius
  generalize scale k v = j
  by_cases h : j ≥ 10
  · simp [combined,sideRadius,seedFee,Nat.min_eq_left (show 5 ≤ j by omega),
      Nat.min_eq_left (show 6 ≤ j by omega),
      Nat.min_eq_left (show 7 ≤ j by omega),
      Nat.min_eq_left (show 8 ≤ j by omega),
      Nat.min_eq_left (show 9 ≤ j by omega),
      Nat.min_eq_left (show 10 ≤ j by omega)]
  · have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem contactTotal (k v : Nat) (u ms : List Cell) :
    combined (fun s => seedBill s k v u ms) + 82750833*(leftOver u ms).length ≤
    82750833*u.length := by
  induction ms generalizing u v with
  | nil => simp [combined,seedBill,leftOver]
  | cons c cs ih =>
    have next := ih (v+1) (dormant u c)
    have cap := Nat.mul_le_mul_left (freshSeeds u c).length (contactCap k v)
    have split := split_length u c
    have total := congrArg (82750833 * ·) split
    simp only [combined,leftOver,seedBill,Nat.mul_add,Nat.mul_left_comm] at cap ⊢
    simp only [Nat.mul_add] at total
    simp only [combined] at next
    omega

theorem six_scale_upper (n k : Nat) (h : Achievable n k) :
    1175815703*k ≤ 83250241536*n + 5506408833024 := by
  obtain ⟨o,m,ho,hm,_,hk⟩ := h
  have bound (s : Cap) : m.length + o.length ≤ seedBill s k 2 o m + 3703 +
      (2*s.val+1)*(k/2^s.val) + (leftOver o m).length := by
    have res := render_cover (s := s) (k := k) (v := 2) (bs := []) (o := o) (u := o)
      (w := []) m hm.2 (by decide) (by omega) (initial_prior o)
      (by simpa [initial,List.map_map,Function.comp_def] using hm.1) hm.1 (by simp)
      (by intro p hp hn; exact False.elim (hn hp))
    have sep := separate s k 2 o m
    have dec (x : Nat) : x+1-2 ≤ x := by omega
    have le := Nat.mul_le_mul_left (2*s.val+1) (dec (k/2^s.val))
    simp at res
    omega
  have b5 := bound cap5
  change m.length + o.length ≤ _ + 3703 + 11*(k/32) + _ at b5
  have b6 := bound cap6
  change m.length + o.length ≤ _ + 3703 + 13*(k/64) + _ at b6
  have b7 := bound cap7
  change m.length + o.length ≤ _ + 3703 + 15*(k/128) + _ at b7
  have b8 := bound cap8
  change m.length + o.length ≤ _ + 3703 + 17*(k/256) + _ at b8
  have b9 := bound cap9
  change m.length + o.length ≤ _ + 3703 + 19*(k/512) + _ at b9
  have b10 := bound cap10
  change m.length + o.length ≤ _ + 3703 + 21*(k/1024) + _ at b10
  have costs := contactTotal k 2 o m
  simp only [combined] at costs
  have unused : (leftOver o m).length ≤ o.length := by
    suffices ∀ u xs : List Cell, (leftOver u xs).length ≤ u.length from this o m
    intro u xs
    induction xs generalizing u with
    | nil => exact Nat.le_refl _
    | cons c cs ih => exact Nat.le_trans (ih _) (List.length_filter_le _ u)
  omega

#print axioms six_scale_upper

/- The following quantities describe the square-cover accounting model.
   Weight m at radius d represents cover weight m * 2^d. Clearing a common
   denominator represents every finite rational mixture in this form. -/
def netSeed (d j : Nat) := if d ≤ j then 8*d-1 else 12*j+8

private def sample (f : Nat → Nat) :=
  432*f 4 + 257*f 5 + 143*f 6 + 77*f 7 + 41*f 8 + 21*f 9 + 29*f 10

private theorem dualRadius (d : Nat) (hd : 0 < d) :
    70500 * 2^d ≤ 2^d * sample (netSeed d) + 70500*(2*d+1) := by
  by_cases h : 10 < d
  · have val : sample (netSeed d) = 70604 := by
      simp [sample,netSeed, show ¬d ≤ 4 by omega, show ¬d ≤ 5 by omega,
        show ¬d ≤ 6 by omega, show ¬d ≤ 7 by omega, show ¬d ≤ 8 by omega,
        show ¬d ≤ 9 by omega, show ¬d ≤ 10 by omega]
    rw [val]
    omega
  · have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

abbrev Mixture := List (Nat × Nat)

def mass (xs : Mixture) := (xs.map (fun (d,m) => m*2^d)).sum

def moveCost (xs : Mixture) := (xs.map (fun (d,m) => m*(2*d+1))).sum

def netCost (xs : Mixture) (j : Nat) :=
  (xs.map (fun (d,m) => (m*2^d)*netSeed d j)).sum

private theorem sampledCost (xs : Mixture) (h : ∀ a ∈ xs, 0 < a.1) :
    70500*mass xs ≤ sample (netCost xs) + 70500*moveCost xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨d,m⟩ := a
    have old := ih (fun a ha => h a (by simp [ha]))
    have one := Nat.mul_le_mul_left m (dualRadius d (h (d,m) (by simp)))
    simp only [mass,moveCost,netCost,sample,List.map_cons,List.sum_cons,
      Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at old one ⊢
    omega

/-- For some contact band, net seed cost divided by effective mass is at
    least 141/2 whenever effective mass (mass minus move cost) is positive. -/
theorem mixture_barrier (xs : Mixture) (h : ∀ a ∈ xs, 0 < a.1) :
    ∃ j ∈ [4,5,6,7,8,9,10], 141*mass xs ≤ 2*netCost xs j + 141*moveCost xs := by
  have cert := sampledCost xs h
  simp only [sample] at cert
  apply Classical.byContradiction
  intro none
  have below (j) (hj : j ∈ [4,5,6,7,8,9,10]) :
      2*netCost xs j + 141*moveCost xs < 141*mass xs :=
    Nat.lt_of_not_ge (fun ge => none ⟨j,hj,ge⟩)
  have h4 := below 4 (by decide)
  have h5 := below 5 (by decide)
  have h6 := below 6 (by decide)
  have h7 := below 7 (by decide)
  have h8 := below 8 (by decide)
  have h9 := below 9 (by decide)
  have h10 := below 10 (by decide)
  omega

#print axioms mixture_barrier

end SteppingStones.Multiscale
