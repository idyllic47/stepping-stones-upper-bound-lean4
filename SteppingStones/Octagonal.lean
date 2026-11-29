import SteppingStones.Core

/-!
Intersect the Chebyshev ball of radius r with a Manhattan ball of
radius 6 (cap 6) or 12 (cap 10). Every move uses both a half-value
parent and a second, distinct parent. The covers share a contact schedule.
-/
namespace SteppingStones.Octagonal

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
private def clipped (d : Nat) (x y : Int) : Bool :=
  decide (x.natAbs + y.natAbs ≤ if d = 6 then 6 else 12)
private def inside (d : Nat) (a p : Cell) := clipped d (p.1-a.1) (p.2-a.2)
private def Full (d : Nat) (w : World) (r : Nat) (p : Cell) := ∀ q, Near r p q → inside d p q → q ∈ w
private def Ext (w z : World) (cost : Nat) := w ⊆ z ∧ z.length ≤ w.length + cost

private theorem Full.mono {d w z r s p} (h : Full d w r p) (sub : w ⊆ z) (le : s ≤ r) :
    Full d z s p := by
  intro q near cut
  apply sub; apply h _ _ cut
  unfold Near at *; omega

private def delta (p a : Cell) : Cell := (a.1-p.1,a.2-p.2)
private instance (r : Nat) (a c : Cell) : Decidable (Near r a c) := by unfold Near; infer_instance
private def patch (d r : Nat) (refs : List (Cell × Nat)) : List Cell :=
  (square r (0,0)).filter fun q => inside d (0,0) q && !(refs.any (fun a => decide (Near a.2 a.1 q) && inside d a.1 q))

private theorem stamp (d : Nat) (w : World) (p : Cell) (r : Nat) (refs : List (Cell × Nat))
    (old : ∀ a ∈ refs, Full d w a.2 (translate p a.1)) :
    ∃ z, Ext w z (patch d r refs).length ∧ Full d z r p := by
  refine ⟨w ++ (patch d r refs).map (translate p),⟨fun _ h => List.mem_append_left _ h,by simp⟩,?_⟩
  intro q near cut
  let u := delta p q
  have hu : Near r (0,0) u := by unfold Near at *; dsimp [u,delta]; omega
  by_cases overlap : ∃ a ∈ refs, Near a.2 a.1 u ∧ inside d a.1 u
  · obtain ⟨a,ha,hn,hcut⟩ := overlap
    apply List.mem_append_left
    apply old a ha
    · unfold Near at *; dsimp [u,delta,translate] at *; omega
    · simpa [inside,u,delta,translate,Int.sub_sub,Int.add_comm,Int.add_left_comm,Int.add_assoc] using hcut
  · apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨u,List.mem_filter.mpr ⟨mem_square hu,?_⟩,?_⟩
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨by simpa [inside,u,delta] using cut, ?_⟩
      simpa [List.any_eq_true] using overlap
    · ext <;> simp [u,delta,translate]

private abbrev Cap := {d : Nat // d ∈ [6,10]}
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

private def seedFee (d r : Nat) :=
  if d = 6 then [9,21,33,36,32,28,26][r]?.getD 0
  else [9,21,33,45,57,69,72,68,64,60,50][r]?.getD 0

private def bandFee (d r : Nat) :=
  if d = 6 then [0,0,0,2,4,6,7][r]?.getD 0
  else [0,0,0,0,0,0,2,4,6,8,13][r]?.getD 0

private def goodSeed (d r : Nat) (u : Cell) : Bool :=
  decide ((patch d (min d (r+1)) [(u,r)]).length ≤ seedFee d r)
private def goodHalf (d r : Nat) (a b : Cell) : Bool :=
  a == b || decide ((patch d r [(a,min d (r+1)),(b,r)]).length ≤ bandFee d r)

private def seedGeometry (d : Nat) :=
  (List.range (d+1)).all (fun r => (square 2 zeroCell).all (goodSeed d r))
private def moveGeometry (d r : Nat) :=
  (ring zeroCell).all (fun a => (ring zeroCell).all (goodHalf d r a))
set_option maxHeartbeats 0 in
private theorem geometry : [6,10].all seedGeometry := by decide +kernel

section
set_option maxHeartbeats 0
private theorem geometry6_0 : moveGeometry 6 0 := by decide +kernel
private theorem geometry6_1 : moveGeometry 6 1 := by decide +kernel
private theorem geometry6_2 : moveGeometry 6 2 := by decide +kernel
private theorem geometry6_3 : moveGeometry 6 3 := by decide +kernel
private theorem geometry6_4 : moveGeometry 6 4 := by decide +kernel
private theorem geometry6_5 : moveGeometry 6 5 := by decide +kernel
private theorem geometry6_6 : moveGeometry 6 6 := by decide +kernel
private theorem geometry10_0 : moveGeometry 10 0 := by decide +kernel
private theorem geometry10_1 : moveGeometry 10 1 := by decide +kernel
private theorem geometry10_2 : moveGeometry 10 2 := by decide +kernel
private theorem geometry10_3 : moveGeometry 10 3 := by decide +kernel
private theorem geometry10_4 : moveGeometry 10 4 := by decide +kernel
private theorem geometry10_5 : moveGeometry 10 5 := by decide +kernel
private theorem geometry10_6 : moveGeometry 10 6 := by decide +kernel
private theorem geometry10_7 : moveGeometry 10 7 := by decide +kernel
private theorem geometry10_8 : moveGeometry 10 8 := by decide +kernel
private theorem geometry10_9 : moveGeometry 10 9 := by decide +kernel
private theorem geometry10_10 : moveGeometry 10 10 := by decide +kernel
private theorem movesCovered (s : Cap) (r : Nat) (hr : r ≤ s.val) :
    moveGeometry s.val r := by
  obtain ⟨d,hd⟩ := s
  simp at hd
  rcases hd with rfl|rfl
  · change r ≤ 6 at hr
    have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact geometry6_0
    · exact geometry6_1
    · exact geometry6_2
    · exact geometry6_3
    · exact geometry6_4
    · exact geometry6_5
    · exact geometry6_6
  · change r ≤ 10 at hr
    have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact geometry10_0
    · exact geometry10_1
    · exact geometry10_2
    · exact geometry10_3
    · exact geometry10_4
    · exact geometry10_5
    · exact geometry10_6
    · exact geometry10_7
    · exact geometry10_8
    · exact geometry10_9
    · exact geometry10_10
end

private theorem shift_back (p a : Cell) : translate p (delta p a) = a := by
  ext <;> simp [translate,delta]
private theorem delta_near {a p r} (h : Near r p a) : Near r zeroCell (delta p a) := by
  dsimp [Near,zeroCell,delta] at *; omega
private theorem delta_ring {a p} (h : MooreAdj a p) : delta p a ∈ ring zeroCell := by
  apply mem_ring
  simp [MooreAdj,zeroCell,delta,Prod.ext_iff] at *
  omega

private theorem installSeed {w : World} {s : Cap} {k v : Nat} {p a : Cell}
    (hn : Near 2 p a) (old : Full s.val w (radius s k v) a) :
    ∃ z, Ext w z (seedFee (sideRadius s) (radius s k v)) ∧ Full s.val z (seedRadius s k v) p := by
  let d := sideRadius s
  let r := radius s k v
  have hr : r ≤ d := Nat.min_le_left ..
  have test := List.all_eq_true.mp geometry d s.property
  have ht := List.all_eq_true.mp (List.all_eq_true.mp test r (List.mem_range.mpr (by omega)))
    (delta p a) (mem_square (delta_near hn))
  have area := of_decide_eq_true ht
  obtain ⟨z,⟨sub,budget⟩,fill⟩ := stamp s.val w p (min d (r+1)) [(delta p a,r)] (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simpa [shift_back] using old)
  exact ⟨z,⟨sub, Nat.le_trans budget (Nat.add_le_add_left area _)⟩,fill⟩

private def unitFee (s : Cap) (k v : Nat) :=
  seedFee (sideRadius s) (radius s k v)

private def earlyFee (v : Nat) := if v ≤ 8 then 529 else 0

private def moveFee (s : Cap) (k v : Nat) :=
  bandFee s.val (radius s k v)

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
    (parent : 8 < v → ∃ a, MooreAdj a c ∧ Full s.val w (radius s k v) a) :
    ∃ z, Ext w z (ps.length * unitFee s k v + earlyFee v) ∧ ∀ p ∈ ps, Full s.val z (seedRadius s k v) p := by
  by_cases early : v ≤ 8
  · have size : (square 11 c).length = 529 := by simp [square]; decide
    refine ⟨w ++ square 11 c, ⟨fun _ h => List.mem_append_left _ h, by
      simp [size,earlyFee,early] <;> omega⟩, ?_⟩
    intro p hp q hq _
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
    have one : ∃ z, Ext w z (unitFee s k v) ∧ Full s.val z (seedRadius s k v) p := by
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
    (number : ∀ e ∈ bs, Full s.val w (radius s k e.2) e.1)
    (seed : ∀ p ∈ o, MooreAdj p c → Full s.val w (seedRadius s k v) p) :
    ∃ z, Ext w z (moveFee s k v) ∧ Full s.val z (radius s k v) c := by
  let r := radius s k v
  have le : r ≤ sideRadius s := Nat.min_le_left ..
  let nb := neighbors (bs++initial o) c
  obtain ⟨e,he,ha,half⟩ := half_parent hv hp hl
  have other : ∃ f ∈ nb, f.1 ≠ e.1 := by
    have n : 2 ≤ nb.length := two_neighbors_required hv hp hl
    cases h : nb with
    | nil => simp [h] at n
    | cons a l =>
      cases l with
      | nil => simp [h] at n
      | cons b rest =>
        have uniq : (nb.map Prod.fst).Nodup := hn.sublist (List.filter_sublist.map _)
        have ne : a.1 ≠ b.1 := by
          have fresh := (List.nodup_cons.mp (by simpa [h] using uniq : (a.1::(b::rest).map Prod.fst).Nodup)).1
          intro eq
          exact fresh (by simp [eq])
        by_cases hit : a.1 = e.1
        · exact ⟨b,by simp,by simpa [←hit] using ne.symm⟩
        · exact ⟨a,by simp,hit⟩
  obtain ⟨f,hf,ne⟩ := other
  obtain ⟨mem,adj⟩ := List.mem_filter.mp hf
  have hb := of_decide_eq_true adj
  have ordinary {g} (hg : g ∈ bs++initial o) (ag : MooreAdj g.1 c) : Full s.val w r g.1 := by
    have prev := hp g hg
    rcases List.mem_append.mp hg with inb|ino
    · exact (number g inb).mono (fun _ h => h) (radius_mono _ _ (by omega))
    · obtain ⟨p,inO,rfl⟩ := List.mem_map.mp ino
      apply (seed p inO ag).mono (fun _ h => h)
      unfold seedRadius
      omega
  have older : Full s.val w (min s.val (r+1)) e.1 := by
    by_cases lt : r < sideRadius s
    · rcases List.mem_append.mp he with inb|ino
      · apply (number e inb).mono (fun _ h => h)
        exact Nat.le_trans (Nat.min_le_right ..) (radius_half half hk lt)
      · obtain ⟨p,inO,rfl⟩ := List.mem_map.mp ino
        exact seed p inO ha
    · apply (ordinary he ha).mono (fun _ h => h)
      change min (sideRadius s) (r+1) ≤ r
      omega
  obtain ⟨z,⟨sub,budget⟩,fill⟩ := stamp s.val w c r
      [(delta c e.1,min s.val (r+1)),(delta c f.1,r)] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · simpa [shift_back] using older
    · simpa [shift_back] using ordinary mem hb)
  have diff : delta c e.1 ≠ delta c f.1 := by
    intro eq
    exact ne (by simpa [shift_back] using congrArg (translate c) eq.symm)
  have test := List.all_eq_true.mp (List.all_eq_true.mp (movesCovered s r le) _ (delta_ring ha)) _ (delta_ring hb)
  have area : (patch s.val r [(delta c e.1,min s.val (r+1)),(delta c f.1,r)]).length ≤ bandFee s.val r := by
    simpa [goodHalf,diff] using test
  exact ⟨z,⟨sub,Nat.le_trans budget (Nat.add_le_add_left area _)⟩,fill⟩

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
    (ho : o.Nodup) (num : ∀ e ∈ bs, Full s.val w (radius s k e.2) e.1)
    (active : ∀ p ∈ o, p ∉ u → Full s.val w (seedRadius s k v) p) :
    bs.length + ms.length + o.length ≤ w.length + bill s k v u ms + (leftOver u ms).length := by
  induction ms generalizing bs v u w with
  | nil =>
    have sub : (bs++initial o).map Prod.fst ⊆ w++u := by
      intro p h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp he with h|h
      · exact List.mem_append_left _ (num e h _ (by simp [Near] <;> omega) (by simp [inside,clipped]))
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        by_cases hu : p ∈ u
        · exact List.mem_append_right _ hu
        · exact List.mem_append_left _ (active p hp hu _ (by simp [Near] <;> omega) (by simp [inside,clipped]))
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
    have live (p) (h : p ∈ o) (hu : p ∉ dormant u c) : Full s.val z (seedRadius s k v) p := by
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


/-- Sum of the positive increments of the move charge over nested label prefixes. -/
private def allowance (s : Cap) (k v : Nat) :=
  if s.val = 6 then 2*(k/8+1-v) + 2*(k/16+1-v) + 2*(k/32+1-v) + (k/64+1-v)
  else 2*(k/64+1-v) + 2*(k/128+1-v) + 2*(k/256+1-v) + 2*(k/512+1-v) + 5*(k/1024+1-v)

set_option maxHeartbeats 4000000 in
private theorem allowance_step (s : Cap) (k v : Nat) :
    moveFee s k v + allowance s k (v+1) ≤ allowance s k v := by
  obtain ⟨d,hd⟩ := s
  simp at hd
  rcases hd with rfl|rfl
  all_goals simp only [moveFee,radius,sideRadius,scale,allowance,↓reduceIte]
  all_goals repeat' split
  all_goals simp [bandFee] <;> omega

private theorem separate (s : Cap) (k v : Nat) (u ms : List Cell) :
    bill s k v u ms ≤ seedBill s k v u ms + 529*(9-v) + allowance s k v := by
  induction ms generalizing v u with
  | nil => simp [bill,seedBill]
  | cons c cs ih =>
    have next := ih (v+1) (dormant u c)
    have cost := allowance_step s k v
    by_cases e : v ≤ 8 <;> simp [bill,seedBill,unitFee,sideRadius,earlyFee,e] <;> omega

private abbrev cap6 : Cap := ⟨6, by decide⟩
private abbrev cap10 : Cap := ⟨10, by decide⟩
private def combined (f : Cap → Nat) := 3*f cap6 + f cap10

private theorem contactCap (k v : Nat) :
    combined (fun s => seedFee s.val (radius s k v)) ≤ 153 := by
  unfold radius
  generalize scale k v = j
  by_cases h : j ≥ 10
  · simp [combined,sideRadius,seedFee,Nat.min_eq_left (show 6 ≤ j by omega),
      Nat.min_eq_left h]
  · have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem contactTotal (k v : Nat) (u ms : List Cell) :
    combined (fun s => seedBill s k v u ms) + 153*(leftOver u ms).length ≤
    153*u.length := by
  induction ms generalizing u v with
  | nil => simp [combined,seedBill,leftOver]
  | cons c cs ih =>
    have next := ih (v+1) (dormant u c)
    have cap := Nat.mul_le_mul_left (freshSeeds u c).length (contactCap k v)
    have split := split_length u c
    have total := congrArg (153 * ·) split
    simp only [combined,leftOver,seedBill,Nat.mul_add,Nat.mul_left_comm] at cap ⊢
    simp only [Nat.mul_add] at total
    simp only [combined] at next
    omega

theorem octagonal_upper (n k : Nat) (h : Achievable n k) :
    2639*k ≤ 152576*n + 15171584 := by
  obtain ⟨o,m,ho,hm,_,hk⟩ := h
  have bound (s : Cap) : m.length + o.length ≤ seedBill s k 2 o m + 3703 +
      allowance s k 2 + (leftOver o m).length := by
    have res := render_cover (s := s) (k := k) (v := 2) (bs := []) (o := o) (u := o)
      (w := []) m hm.2 (by decide) (by omega) (initial_prior o)
      (by simpa [initial,List.map_map,Function.comp_def] using hm.1) hm.1 (by simp)
      (by intro p hp hn; exact False.elim (hn hp))
    have sep := separate s k 2 o m
    simp at res
    omega
  have b6 := bound cap6
  have b10 := bound cap10
  have drop (x : Nat) : x+1-2 ≤ x := by omega
  have quota (q : Nat) : q*(k/q+1-2) ≤ k :=
    Nat.le_trans (Nat.mul_le_mul_left q (drop (k/q))) (Nat.mul_div_le k q)
  have six (a b c d : Nat) (ha : 8*a ≤ k) (hb : 16*b ≤ k)
      (hc : 32*c ≤ k) (hd : 64*d ≤ k) : 64*(2*a+2*b+2*c+d) ≤ 29*k := by omega
  have ten (a b c d e : Nat) (ha : 64*a ≤ k) (hb : 128*b ≤ k) (hc : 256*c ≤ k)
      (hd : 512*d ≤ k) (he : 1024*e ≤ k) : 1024*(2*a+2*b+2*c+2*d+5*e) ≤ 65*k := by omega
  have fee6 : 64*allowance cap6 k 2 ≤ 29*k :=
    six _ _ _ _ (quota 8) (quota 16) (quota 32) (quota 64)
  have fee10 : 1024*allowance cap10 k 2 ≤ 65*k :=
    ten _ _ _ _ _ (quota 64) (quota 128) (quota 256) (quota 512) (quota 1024)
  have costs := contactTotal k 2 o m
  simp only [combined] at costs
  have unused : (leftOver o m).length ≤ o.length := by
    suffices ∀ u xs : List Cell, (leftOver u xs).length ≤ u.length from this o m
    intro u xs
    induction xs generalizing u with
    | nil => exact Nat.le_refl _
    | cons c cs ih => exact Nat.le_trans (ih _) (List.length_filter_le _ u)
  omega

/-- Eventual ratio bound at every reciprocal-integer precision, without
    needing a real-analysis library or a choice of a maximizing play. -/
theorem asymptotic_octagonal (q : Nat) :
    ∃ N, ∀ n ≥ N, ∀ k, Achievable n k → 2639*q*k ≤ (152576*q+1)*n := by
  refine ⟨15171584*q,?_⟩
  intro n hn k h
  have bound := Nat.mul_le_mul_right q (octagonal_upper n k h)
  calc
    2639*q*k = (2639*k)*q := by ac_rfl
    _ ≤ (152576*n + 15171584)*q := bound
    _ = 152576*q*n + 15171584*q := by rw [Nat.add_mul]; ac_rfl
    _ ≤ 152576*q*n + n := Nat.add_le_add_left hn _
    _ = (152576*q+1)*n := by simp [Nat.add_mul]

theorem below_fifty_eight {n k : Nat} (large : 31218 ≤ n) (h : Achievable n k) :
    k < 58*n := by
  have := octagonal_upper n k h
  omega

#print axioms octagonal_upper
end SteppingStones.Octagonal
