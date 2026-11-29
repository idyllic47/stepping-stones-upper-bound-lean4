import Std

namespace SteppingStones

abbrev Cell := Int × Int
abbrev Board := List (Cell × Nat)

def MooreAdj (p q : Cell) : Prop :=
  p ≠ q ∧ q.1 - 1 ≤ p.1 ∧ p.1 ≤ q.1 + 1 ∧ q.2 - 1 ≤ p.2 ∧ p.2 ≤ q.2 + 1

instance (p q : Cell) : Decidable (MooreAdj p q) := by unfold MooreAdj; infer_instance

def mooreAdj (p q : Cell) := decide (MooreAdj p q)
def neighbors (b : Board) (c : Cell) := b.filter (fun e => mooreAdj e.1 c)
def neighborSum (b : Board) (c : Cell) := ((neighbors b c).map Prod.snd).sum
def legal (b : Board) (v : Nat) (c : Cell) :=
  !(b.any (fun e => e.1 == c)) && (neighborSum b c == v)

def play (b : Board) (v : Nat) : List Cell → Bool
  | [] => true
  | c :: cs => legal b v c && play ((c,v)::b) (v+1) cs

def initial (ones : List Cell) : Board := ones.map (fun c => (c,1))
def ValidSequence (ones moves : List Cell) : Prop := ones.Nodup ∧ play (initial ones) 2 moves
abbrev ValidPlay := ValidSequence
instance (o m : List Cell) : Decidable (ValidSequence o m) := by unfold ValidSequence; infer_instance

def Achievable (n k : Nat) := ∃ o m, o.length = n ∧ ValidSequence o m ∧ 0 < n ∧ m.length + 1 = k

def ones1 : List Cell := [(0, 0)]
def moves1 : List Cell := []
theorem witness_n1 : Achievable 1 1 :=
  ⟨ones1, moves1, rfl, by decide, by decide, rfl⟩

def ones2 : List Cell := [(2, 1), (4, 3)]
def moves2 : List Cell := [(3, 2), (2, 2), (1, 1), (1, 0), (3, 3), (3, 4), (1, 2), (0, 0), (2, 0), (3, 0), (0, 2), (2, 4), (4, 4), (5, 3), (5, 2)]
theorem witness_n2 : Achievable 2 16 :=
  ⟨ones2, moves2, rfl, by decide, by decide, rfl⟩

def ones3 : List Cell := [(2, 2), (2, 8), (4, 4)]
def moves3 : List Cell := [(3, 3), (3, 4), (4, 5), (5, 5), (2, 3), (1, 2), (1, 1), (4, 6), (3, 7), (2, 7), (1, 8), (2, 9), (3, 9), (0, 2), (2, 1), (3, 1), (5, 6), (4, 2), (5, 3), (2, 6), (0, 3), (6, 6), (1, 0), (6, 4), (1, 9), (3, 10), (1, 4)]
theorem witness_n3 : Achievable 3 28 :=
  ⟨ones3, moves3, rfl, by decide, by decide, rfl⟩

def ones4 : List Cell := [(3, 2), (7, 4), (9, 6), (12, 4)]
def moves4 : List Cell := [(8, 5), (8, 4), (7, 3), (6, 3), (9, 5), (10, 6), (8, 3), (6, 2), (6, 4), (6, 5), (8, 2), (7, 6), (5, 2), (4, 3), (3, 3), (2, 2), (2, 1), (9, 4), (9, 2), (7, 1), (8, 6), (5, 1), (6, 6), (10, 4), (11, 3), (12, 3), (13, 4), (13, 5), (9, 7), (4, 4), (9, 1), (11, 5), (2, 3), (1, 1), (3, 1), (6, 7), (10, 7)]
theorem witness_n4 : Achievable 4 38 :=
  ⟨ones4, moves4, rfl, by decide, by decide, rfl⟩

def ones5 : List Cell := [(1, 7), (4, 3), (8, 5), (10, 1), (10, 6)]
def moves5 : List Cell := [(9, 6), (8, 6), (7, 5), (7, 4), (9, 7), (9, 5), (9, 4), (6, 5), (5, 4), (4, 4), (3, 3), (8, 3), (9, 2), (6, 3), (5, 2), (7, 6), (10, 5), (11, 6), (11, 7), (4, 5), (10, 3), (11, 2), (11, 1), (11, 0), (10, 8), (8, 2), (8, 7), (4, 2), (5, 6), (6, 2), (3, 5), (2, 6), (2, 7), (1, 8), (0, 7), (0, 6), (8, 4), (12, 6), (11, 4), (8, 1), (9, 0), (6, 4), (2, 4), (4, 1), (11, 8), (12, 2), (7, 7), (12, 0)]
theorem witness_n5 : Achievable 5 49 :=
  ⟨ones5, moves5, rfl, by decide, by decide, rfl⟩

def ones6 : List Cell := [(4, 10), (6, 8), (7, 12), (9, 5), (12, 4), (15, 1)]
def moves6 : List Cell := [(5, 9), (4, 9), (3, 10), (4, 11), (5, 8), (6, 7), (7, 7), (6, 9), (3, 11), (6, 10), (7, 11), (8, 11), (2, 11), (7, 6), (8, 5), (9, 4), (10, 5), (11, 4), (12, 3), (13, 3), (14, 2), (14, 1), (14, 0), (7, 8), (8, 12), (8, 13), (2, 10), (3, 12), (6, 6), (5, 10), (2, 9), (8, 8), (8, 4), (3, 8), (10, 3), (5, 6), (11, 5), (9, 11), (8, 6), (12, 2), (1, 11), (14, 3), (4, 12), (7, 10), (4, 8), (13, 0), (15, 0), (16, 1), (16, 2), (8, 3), (9, 10), (9, 13), (7, 13), (6, 13), (1, 12), (10, 6), (12, 5), (13, 5), (1, 9)]
theorem witness_n6 : Achievable 6 60 :=
  ⟨ones6, moves6, rfl, by decide, by decide, rfl⟩

def ones7 : List Cell := [(2, 2), (5, 5), (7, 7), (10, 4), (10, 13), (11, 8), (15, 11)]
def moves7 : List Cell := [(6, 6), (7, 6), (8, 7), (8, 8), (6, 5), (5, 4), (4, 4), (9, 8), (10, 9), (11, 9), (12, 8), (12, 7), (8, 9), (4, 3), (3, 2), (3, 1), (9, 7), (7, 9), (6, 8), (11, 10), (5, 7), (4, 6), (9, 10), (13, 7), (8, 6), (9, 5), (10, 5), (11, 4), (10, 3), (9, 3), (12, 10), (7, 10), (2, 1), (1, 2), (1, 3), (7, 5), (13, 6), (4, 5), (3, 3), (11, 6), (5, 8), (7, 4), (13, 9), (14, 10), (15, 10), (16, 11), (15, 12), (14, 12), (6, 3), (3, 0), (6, 10), (12, 11), (11, 12), (11, 13), (11, 14), (8, 11), (9, 12), (9, 13), (9, 14), (10, 2), (3, 6), (7, 8), (4, 8), (5, 2), (10, 10), (11, 7), (4, 0), (14, 8), (1, 1), (0, 3)]
theorem witness_n7 : Achievable 7 71 :=
  ⟨ones7, moves7, rfl, by decide, by decide, rfl⟩



structure Isometry (f : Cell → Cell) : Prop where
  inj : ∀ a b, f a = f b ↔ a = b
  adj : ∀ a b, MooreAdj (f a) (f b) ↔ MooreAdj a b

def image (f : Cell → Cell) (b : Board) := b.map (fun e => (f e.1, e.2))

private theorem imageLegal {f} (h : Isometry f) (b : Board) (c : Cell) (v : Nat) :
    legal (image f b) v (f c) = legal b v c := by
  have hs : neighborSum (image f b) (f c) = neighborSum b c := by
    induction b with
    | nil => rfl
    | cons e es ih =>
      simp only [neighborSum, neighbors, image, List.map_cons, List.filter_cons,
        mooreAdj, h.adj] at *
      split <;> simp_all
  have eq (a : Cell) : (f a == f c) = (a == c) := by
    apply Bool.eq_iff_iff.mpr
    simpa using h.inj a c
  unfold legal
  rw [hs]
  simp [image, List.any_map, Function.comp_def, eq]

theorem mapPlay {f} (h : Isometry f) (b : Board) (v : Nat) (m : List Cell) :
    play (image f b) v (m.map f) = play b v m := by
  induction m generalizing b v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, play, imageLegal h]
    rw [← ih ((c,v)::b) (v+1)]
    rfl

theorem mapValid {f} (h : Isometry f) {o m} (hv : ValidSequence o m) :
    ValidSequence (o.map f) (m.map f) := by
  refine ⟨hv.1.map f (fun a b ne eq => ne ((h.inj a b).mp eq)), ?_⟩
  have hi : initial (o.map f) = image f (initial o) := by simp [initial, image, List.map_map, Function.comp_def]
  rw [hi, mapPlay h]
  exact hv.2

def translate (d p : Cell) : Cell := (p.1+d.1,p.2+d.2)
theorem translationIso (d : Cell) : Isometry (translate d) := by
  constructor <;> intro a b <;> simp [translate, MooreAdj, Prod.ext_iff] <;> omega

theorem achievable_translate (d : Cell) {o m} (h : ValidSequence o m) :
    ValidSequence (o.map (translate d)) (m.map (translate d)) := mapValid (translationIso d) h

/-- Swap the axes optionally, then independently reflect them. -/
def d4 (swap flipX flipY : Bool) (p : Cell) : Cell :=
  let (x,y) := if swap then (p.2,p.1) else p
  (if flipX then -x else x, if flipY then -y else y)

theorem d4Iso (s x y : Bool) : Isometry (d4 s x y) := by
  cases s <;> cases x <;> cases y <;> constructor <;> intro a b <;>
    simp [d4, MooreAdj, Prod.ext_iff] <;> omega

theorem achievable_d4 (s x y : Bool) {o m} (h : ValidSequence o m) :
    ValidSequence (o.map (d4 s x y)) (m.map (d4 s x y)) := mapValid (d4Iso s x y) h

def prior (b : Board) (v : Nat) := ∀ e ∈ b, e.2 < v

theorem initial_prior (o : List Cell) : prior (initial o) 2 := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  exact Nat.lt_succ_self 1

theorem next_prior {b v} (h : prior b v) (c : Cell) : prior ((c,v)::b) (v+1) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · simp
  · exact Nat.lt_trans (h e he) (by omega)

theorem two_neighbors_required {b v c} (hv : 0 < v) (hp : prior b v) (h : legal b v c) :
    2 ≤ (neighbors b c).length := by
  have hs : ((neighbors b c).map Prod.snd).sum = v := by simpa [legal, neighborSum] using (Bool.and_eq_true_iff.mp h).2
  cases hn : neighbors b c with
  | nil => simp [hn] at hs; omega
  | cons e es =>
    have he : e ∈ neighbors b c := by simp [hn]
    have lt := hp e (List.mem_filter.mp he).1
    cases es <;> simp_all

theorem exact_a1 (k) : Achievable 1 k → k ≤ 1 := by
  rintro ⟨o,m,ho,hm,_,rfl⟩
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ho
  cases m with
  | nil => decide
  | cons c cs =>
    have h := two_neighbors_required (by decide : 0 < 2) (initial_prior [a]) (Bool.and_eq_true_iff.mp hm.2).1
    have h' := List.length_filter_le (fun e : Cell × Nat => mooreAdj e.1 c) (initial [a])
    simp [neighbors,initial] at h h' 
    omega


def ring (p : Cell) : List Cell :=
  [ (p.1 + (-1),p.2 + (-1)), (p.1 + (-1),p.2 + (0)), (p.1 + (-1),p.2 + (1)), (p.1 + (0),p.2 + (-1)), (p.1 + (0),p.2 + (1)), (p.1 + (1),p.2 + (-1)), (p.1 + (1),p.2 + (0)), (p.1 + (1),p.2 + (1)) ]

theorem mem_ring {p c : Cell} (h : MooreAdj p c) : c ∈ ring p := by
  simp [MooreAdj, Prod.ext_iff] at h
  simp [ring, Prod.ext_iff]
  omega


/-- A move has an earlier neighbor of at most half its value. -/
theorem half_parent {b v c} (hv : 0 < v) (hp : prior b v) (hl : legal b v c) :
    ∃ e ∈ b, MooreAdj e.1 c ∧ 2 * e.2 ≤ v := by
  have hn := two_neighbors_required hv hp hl
  have hs := (Bool.and_eq_true_iff.mp hl).2
  simp only [beq_iff_eq,neighborSum] at hs
  cases he : neighbors b c with
  | nil => simp_all
  | cons a rest =>
    cases rest with
    | nil => simp_all
    | cons d ds =>
      have small : 2*a.2 ≤ v ∨ 2*d.2 ≤ v := by simp [he] at hs; omega
      have get (e) (hm : e ∈ neighbors b c) (lt : 2*e.2 ≤ v) :
          ∃ e ∈ b, MooreAdj e.1 c ∧ 2*e.2 ≤ v := by
        obtain ⟨hb,ha⟩ := List.mem_filter.mp hm
        exact ⟨e,hb,of_decide_eq_true ha,lt⟩
      rcases small with h|h
      · exact get a (by simp [he]) h
      · exact get d (by simp [he]) h

private theorem filter_length_mono {α} (p q : α → Bool) (l : List α)
    (h : ∀ e ∈ l, p e → q e) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun e he => h e (by simp [he]))
    have ha := h a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- A region closed under adjacency among the occupied cells of the final
board needs two starting stones before it can contain any numbered move. -/
private theorem region_bound_aux (r : Cell → Bool) {b v m}
    (hv : 0 < v) (hp : prior b v) (hm : play b v m)
    (closed : ∀ c ∈ m, r c → ∀ p, p ∈ b.map Prod.fst ++ m → MooreAdj p c → r p)
    (hit : ∃ c ∈ m, r c) : 2 ≤ (b.filter (fun e => r e.1)).length := by
  induction m generalizing b v with
  | nil => simp at hit
  | cons c cs ih =>
    obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp hm
    by_cases hc : r c
    · apply Nat.le_trans (two_neighbors_required hv hp hl)
      apply filter_length_mono
      intro e he ha
      apply closed c (by simp) hc e.1 _ (of_decide_eq_true ha)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    · obtain ⟨q,hq,hr⟩ := hit
      have hqs : q ∈ cs := by rcases List.mem_cons.mp hq with rfl|h <;> simp_all
      have next := ih (by omega) (next_prior hp c) ht (by
        intro a ha hra p hmem adj
        apply closed a (by simp [ha]) hra p _ adj
        simp only [List.map_cons,List.cons_append,List.mem_cons,List.mem_append] at hmem ⊢
        grind) ⟨q,hqs,hr⟩
      simpa [List.filter_cons,hc] using next

theorem component_seed_bound (r : Cell → Bool) {o m} (h : ValidPlay o m)
    (closed : ∀ c ∈ m, r c → ∀ p ∈ o ++ m, MooreAdj p c → r p)
    (hit : ∃ c ∈ m, r c) : 2 ≤ (o.filter r).length := by
  have hh := region_bound_aux r (by decide : 0 < 2) (initial_prior o) h.2
    (by simpa [initial,List.map_map,Function.comp_def] using closed) hit
  simpa [initial,List.filter_map,Function.comp_def] using hh


def Near (d : Nat) (a c : Cell) : Prop :=
  a.1 - d ≤ c.1 ∧ c.1 ≤ a.1 + d ∧ a.2 - d ≤ c.2 ∧ c.2 ≤ a.2 + d

def ancestry (b : Board) := ∀ e ∈ b, ∀ d : Nat, ∃ a ∈ b,
  Near d a.1 e.1 ∧ (a.2 = 1 ∨ 2^d * a.2 ≤ e.2)

private theorem initial_ancestry (o : List Cell) : ancestry (initial o) := by
  intro e he d
  refine ⟨e,he,by simp [Near] <;> omega, Or.inl ?_⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem next_ancestry {b c v} (ha : ancestry b) (hv : 0 < v) (hp : prior b v)
    (hl : legal b v c) : ancestry ((c,v)::b) := by
  intro e he d
  rcases List.mem_cons.mp he with rfl | he
  · cases d with
    | zero => exact ⟨(c,v),by simp,by simp [Near],Or.inr (by simp)⟩
    | succ d =>
      obtain ⟨p,hp',hadj,hhalf⟩ := half_parent hv hp hl
      obtain ⟨a,ham,hnear,hsmall⟩ := ha p hp' d
      refine ⟨a,List.mem_cons_of_mem _ ham,?_,?_⟩
      · unfold Near at *
        unfold MooreAdj at hadj
        dsimp at *; omega
      · rcases hsmall with h|h
        · exact Or.inl h
        · apply Or.inr
          have := Nat.mul_le_mul_left 2 h
          simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
            Nat.le_trans this hhalf
  · obtain ⟨a,ham,rest⟩ := ha e he d
    exact ⟨a,List.mem_cons_of_mem _ ham,rest⟩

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

private theorem squares_length (d : Nat) (b : Board) :
    (b.flatMap (fun e => square d e.1)).length = b.length * ((2*d+1)*(2*d+1)) := by
  have single (p : Cell) : (square d p).length = (2*d+1)*(2*d+1) := by
    unfold square
    generalize he : List.range (2*d+1) = l
    have len := congrArg List.length he
    simp only [List.length_range] at len
    rw [len]
    have aux (xs : List Nat) : (xs.flatMap (fun (i : Nat) => l.map fun (j : Nat) => ((p.1-d+(i:Int)),p.2-d+(j:Int)))).length =
        xs.length * l.length := by
      induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]
    exact aux l
  induction b with
  | nil => simp
  | cons e b ih => simp [single,ih,Nat.succ_mul,Nat.add_comm]

def anchors (b : Board) (limit : Nat) := b.filter (fun e => decide (e.2 ≤ limit))

private theorem cover_count {b : Board} (ha : ancestry b) (hn : (b.map Prod.fst).Nodup)
    {k : Nat} (hp : prior b (k+1)) :
    b.length ≤ (anchors b (max 1 (k/2048))).length * 529 := by
  let small := anchors b (max 1 (k/2048))
  have sub : b.map Prod.fst ⊆ small.flatMap (fun e => square 11 e.1) := by
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    obtain ⟨a,ham,near,weight⟩ := ha e he 11
    have bound := hp e he
    change a.2 = 1 ∨ 2048*a.2 ≤ e.2 at weight
    exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨ham,decide_eq_true (by omega)⟩,mem_square near⟩
  have hh := hn.length_le_of_subset sub
  rw [squares_length,List.length_map] at hh
  exact hh

/-- Gerbicz's eleven-step covering argument, counting all occupied cells. -/
theorem linear_upper_bound (n k : Nat) (h : Achievable n k) :
    n + k - 1 ≤ 529 * (n + (k/2048 - 1)) := by
  obtain ⟨o,m,ho,hvalid,_,hk⟩ := h
  let limit := max 1 (k/2048)
  have aux {b : Board} {v : Nat} (ms : List Cell) (hm : play b v ms)
      (hv : 2 ≤ v) (endv : v+ms.length = k+1) (hp : prior b v)
      (ha : ancestry b) (hn : (b.map Prod.fst).Nodup)
      (hlen : b.length = n+(v-2))
      (hs : (anchors b limit).length ≤ n+(min (v-1) limit - 1)) :
      n+k-1 ≤ 529*(n+(k/2048-1)) := by
    induction ms generalizing b v with
    | nil =>
      simp at endv
      subst v
      have hh := cover_count ha hn hp
      dsimp [limit] at hs
      omega
    | cons c cs ih =>
      obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp hm
      have free : c ∉ b.map Prod.fst := by
        have := (Bool.and_eq_true_iff.mp hl).1
        intro hc
        obtain ⟨e,he,heq⟩ := List.mem_map.mp hc
        have yes : b.any (fun a => a.1 == c) = true := List.any_eq_true.mpr ⟨e,he,beq_iff_eq.mpr heq⟩
        simp_all
      apply ih ht (by omega) (by simp at endv; omega) (next_prior hp c)
        (next_ancestry ha (by omega) hp hl) (by simpa using And.intro free hn)
        (by simp; omega)
      by_cases hlim : v ≤ limit <;> simp [anchors,hlim] at * <;> omega
  apply aux m hvalid.2 (by decide) (by omega) (initial_prior o) (initial_ancestry o)
    (by simpa [initial,List.map_map,Function.comp_def] using hvalid.1) (by simp [initial,ho])
  have hh := List.length_filter_le (fun e : Cell × Nat => decide (e.2 ≤ limit)) (initial o)
  simp only [initial,List.length_map,ho] at hh
  exact Nat.le_trans hh (by omega)

theorem linear_upper_explicit (n k : Nat) (h : Achievable n k) : k < 714*n := by
  have hh := linear_upper_bound n k h
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega



private theorem sum_append (t b : Board) (c : Cell) :
    neighborSum (t++b) c = neighborSum t c + neighborSum b c := by
  simp [neighborSum,neighbors,List.filter_append]

/- Two simultaneous covers. Each footprint is a closed king-distance square. -/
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

private def sideRadius (large : Bool) : Nat := if large then 6 else 5
private def seedCap (large early : Bool) : Nat :=
  if early then (if large then 69 else 40) else 57

private def scale (k v : Nat) : Nat :=
  if 64*v ≤ k then 6 else if 32*v ≤ k then 5 else if 16*v ≤ k then 4
  else if 8*v ≤ k then 3 else if 4*v ≤ k then 2 else if 2*v ≤ k then 1 else 0
private def radius (large : Bool) (k v : Nat) := min (sideRadius large) (scale k v)
private def seedRadius (large : Bool) (k v : Nat) := min (sideRadius large) (radius large k v + 1)

private theorem scale_mono {k u v} (h : u ≤ v) : scale k v ≤ scale k u := by
  unfold scale; split <;> repeat' first | split | omega
private theorem radius_mono (s k) {u v} (h : u ≤ v) : radius s k v ≤ radius s k u :=
  by have := scale_mono (k := k) h; unfold radius; omega
private theorem seedRadius_mono (s k) {u v} (h : u ≤ v) : seedRadius s k v ≤ seedRadius s k u :=
  by have := radius_mono s k h; unfold seedRadius; omega
private theorem radius_full (s : Bool) (k v : Nat) :
    radius s k v = sideRadius s ↔ (if s then 64 else 32)*v ≤ k := by
  cases s <;> simp [radius,sideRadius,scale] <;> repeat' first | split | omega
set_option maxHeartbeats 2000000 in
private theorem radius_half {s k u v} (h : 2*u ≤ v) (hk : v ≤ k) (low : radius s k v < sideRadius s) :
    radius s k v + 1 ≤ radius s k u := by
  cases s <;> unfold radius sideRadius scale at * <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;>
    repeat' first | split at * | omega


private def zeroCell : Cell := (0,0)
private def seedFee (d r : Nat) := if r=d then 8*d else 12*r+9
private def goodSeed (d r : Nat) (u : Cell) : Bool :=
  decide ((patch (min d (r+1)) [(u,r)]).length ≤ seedFee d r)
private def goodMove (d : Nat) (a b : Cell) : Bool :=
  a == b || decide ((patch d [(a,d),(b,d)]).length ≤ 2*d+1)

set_option maxHeartbeats 0 in
private theorem geometry : [5,6].all (fun d =>
    (List.range (d+1)).all (fun r => (square 2 zeroCell).all (goodSeed d r)) &&
    (ring zeroCell).all (fun a => (ring zeroCell).all (goodMove d a))) := by decide +kernel

private theorem side_mem (s : Bool) : sideRadius s ∈ [5,6] := by cases s <;> decide
private theorem shift_back (p a : Cell) : translate p (delta p a) = a := by
  ext <;> simp [translate,delta]
private theorem delta_near {a p r} (h : Near r p a) : Near r zeroCell (delta p a) := by
  dsimp [Near,zeroCell,delta] at *; omega
private theorem delta_ring {a p} (h : MooreAdj a p) : delta p a ∈ ring zeroCell := by
  apply mem_ring
  simp [MooreAdj,zeroCell,delta,Prod.ext_iff] at *
  omega

private theorem installSeed {w : World} {s : Bool} {k v : Nat} {p a : Cell}
    (hn : Near 2 p a) (old : Full w (radius s k v) a) :
    ∃ z, Ext w z (seedCap s (decide (32*v ≤ k))) ∧ Full z (seedRadius s k v) p := by
  let d := sideRadius s
  let r := radius s k v
  have hr : r ≤ d := Nat.min_le_left .. 
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry d (side_mem s))).1
  have ht := List.all_eq_true.mp (List.all_eq_true.mp test r (List.mem_range.mpr (by omega)))
    (delta p a) (mem_square (delta_near hn))
  have area := of_decide_eq_true ht
  have cap : seedFee d r ≤ seedCap s (decide (32*v ≤ k)) := by
    dsimp [r,d,radius,seedFee,seedCap,sideRadius,scale]
    split <;> cases s <;> simp_all <;> repeat' first | split at * | omega
  obtain ⟨z,⟨sub,budget⟩,fill⟩ := stamp w p (min d (r+1)) [(delta p a,r)] (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simpa [shift_back] using old)
  exact ⟨z,⟨sub,by omega⟩,fill⟩

private theorem installMove {w : World} {s : Bool} {p a b : Cell}
    (ha : MooreAdj a p) (hb : MooreAdj b p) (hne : a ≠ b)
    (wa : Full w (sideRadius s) a) (wb : Full w (sideRadius s) b) :
    ∃ z, Ext w z (2*sideRadius s+1) ∧ Full z (sideRadius s) p := by
  let d := sideRadius s
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry d (side_mem s))).2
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
  exact ⟨z,⟨sub,by omega⟩,fill⟩


private def unitFee (s : Bool) (k v : Nat) := seedCap s (decide (32*v ≤ k)) + if v ≤ 8 then 169 else 0
private def moveFee (s : Bool) (k v : Nat) :=
  if (if s then 64 else 32)*v ≤ k then 2*sideRadius s+1 else 0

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

private theorem enroll {s : Bool} {k v : Nat} {c : Cell} (ps : List Cell) (w : World)
    (adj : ∀ p ∈ ps, MooreAdj p c)
    (parent : 8 < v → ∃ a, MooreAdj a c ∧ Full w (radius s k v) a) :
    ∃ z, Ext w z (ps.length * unitFee s k v) ∧ ∀ p ∈ ps, Full z (seedRadius s k v) p := by
  induction ps generalizing w with
  | nil => exact ⟨w,⟨fun _ h => h,by simp⟩,by simp⟩
  | cons p ps ih =>
    have one : ∃ z, Ext w z (unitFee s k v) ∧ Full z (seedRadius s k v) p := by
      by_cases early : v ≤ 8
      · have size : (square 6 p).length = 169 := by simp [square]; decide
        refine ⟨w++square 6 p,⟨fun _ h => List.mem_append_left _ h,by simp [size,unitFee,early]⟩,?_⟩
        intro q hq
        apply List.mem_append_right
        apply mem_square
        have cap : seedRadius s k v ≤ 6 := by cases s <;> simp [seedRadius,sideRadius] <;> omega
        unfold Near at *; omega
      · obtain ⟨a,ha,old⟩ := parent (by omega)
        have near := adj p (by simp)
        have both : Near 2 p a := by unfold MooreAdj at *; unfold Near; omega
        simpa [unitFee,early] using installSeed both old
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
        simpa [moveFee,(radius_full s k v).mp low,show radius s k v = _ from low] using res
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
private def bill (s : Bool) (k v : Nat) (u : List Cell) : List Cell → Nat
  | [] => 0
  | c::cs => (freshSeeds u c).length * unitFee s k v + moveFee s k v +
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

private theorem bill_bound (k v : Nat) (u ms : List Cell) (hn : u.Nodup) :
    12*bill false k v u ms + 17*bill true k v u ms + 1653*(leftOver u ms).length ≤
      1653*u.length + 39208*(9-v) + 132*(k/32+1-v) + 221*(k/64+1-v) := by
  induction ms generalizing v u with
  | nil => simp [bill,leftOver]; omega
  | cons c cs ih =>
    have next := ih (v+1) (dormant u c) (hn.filter _)
    have count := split_length u c
    have cap : (freshSeeds u c).length ≤ 8 := adjacent_seed_count hn c
    simp only [bill,leftOver]
    by_cases e : v ≤ 8 <;> by_cases m : 32*v ≤ k <;> by_cases l : 64*v ≤ k <;>
      simp [unitFee,moveFee,seedCap,sideRadius,e,m,l] <;> omega

/-- Combining radius-five and radius-six covers by the first use of each seed. -/
theorem two_scale_upper (n k : Nat) (h : Achievable n k) :
    1371*k ≤ 103936*n + 17567040 := by
  obtain ⟨o,m,ho,hm,_,hk⟩ := h
  have bound (s : Bool) : m.length + o.length ≤ bill s k 2 o m + (leftOver o m).length := by
    have res := render_cover (s := s) (k := k) (v := 2) (bs := []) (o := o) (u := o)
      (w := []) m hm.2 (by decide) (by omega) (initial_prior o)
      (by simpa [initial,List.map_map,Function.comp_def] using hm.1) hm.1 (by simp) (by intro p hp hn; exact False.elim (hn hp))
    simpa using res
  have a := bound false
  have b := bound true
  have cost := bill_bound k 2 o m hm.1
  have dormant_le (u : List Cell) (xs : List Cell) : (leftOver u xs).length ≤ u.length := by
    induction xs generalizing u with
    | nil => simp [leftOver]
    | cons c cs ih =>
      exact Nat.le_trans (ih _) (List.length_filter_le _ u)
  have := dormant_le o m
  omega

#print axioms two_scale_upper



#print axioms achievable_translate
#print axioms achievable_d4
#print axioms initial_prior
#print axioms next_prior
#print axioms two_neighbors_required
#print axioms half_parent
#print axioms component_seed_bound
#print axioms exact_a1
#print axioms linear_upper_bound
#print axioms linear_upper_explicit
#print axioms witness_n1
#print axioms witness_n2
#print axioms witness_n3
#print axioms witness_n4
#print axioms witness_n5
#print axioms witness_n6
#print axioms witness_n7

end SteppingStones
