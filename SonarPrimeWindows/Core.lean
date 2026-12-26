module

public import SonarPrimeWindows.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace SonarSequences

set_option maxHeartbeats 1000000

theorem isSonarSequence_truncate {m n k : ℕ} (hkn : k ≤ n) (f : Fin n → Fin m)
    (hf : IsSonarSequence f) :
    IsSonarSequence (fun i : Fin k => f ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩) := by
  intro i j r s hij hrs hdisp
  have h := hf ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
    ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
    ⟨r.val, lt_of_lt_of_le r.isLt hkn⟩
    ⟨s.val, lt_of_lt_of_le s.isLt hkn⟩ hij hrs hdisp
  have hir := congrArg (fun x : Fin n => x.val) h.1
  have hjs := congrArg (fun x : Fin n => x.val) h.2
  exact ⟨Fin.ext hir, Fin.ext hjs⟩

theorem isSonarSequence_weaken {m m' n : ℕ} (hm : m ≤ m') (f : Fin n → Fin m)
    (hf : IsSonarSequence f) :
    IsSonarSequence (fun i : Fin n =>
      (⟨(f i).val, lt_of_lt_of_le (f i).isLt hm⟩ : Fin m')) := by
  intro i j r s hij hrs hdisp
  exact hf i j r s hij hrs hdisp

lemma cast_ne_zero {p : ℕ} [Fact p.Prime] (n : ℕ)
    (hn : 0 < n ∧ n < p) : (n : ZMod p) ≠ 0 := by
  intro he
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.2, ZMod.val_zero] at h
  omega

lemma quadratic_criterion {p n k : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hn : n ≤ p + 3) (f : Fin n → Fin k)
    (a b c : ZMod p) (ha : a ≠ 0) (e : ℤ)
    (poly : ∀ i, ((f i).val : ZMod p) =
      a * (i.val : ZMod p) ^ 2 + b * i.val + c)
    (edge : ∀ i j : Fin n, j.val = i.val + p →
      ((f j).val : ℤ) - (f i).val = (p : ℤ) * ((i.val : ℤ) - 1) + e) :
    IsSonarSequence f := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    simpa using cast_ne_zero (p := p) 2 (by omega)
  have gap (x y : Fin n) (hxy : x.val < y.val)
      (hz : (x.val : ZMod p) = y.val) : y.val = x.val + p := by
    have small (v : Fin n) :
        v.val % p = if v.val < p then v.val else v.val - p := by
      split
      · exact Nat.mod_eq_of_lt ‹v.val < p›
      · rw [Nat.mod_eq_sub_mod (show p ≤ v.val by omega),
          Nat.mod_eq_of_lt (show v.val - p < p by omega)]
    have h := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, small x, small y] at h
    split_ifs at h <;> omega
  have uniqueGap (x y z w : Fin n) (hxy : x.val < y.val)
      (hz : (x.val : ZMod p) = y.val)
      (hx : (y.val : ℤ) - x.val = (w.val : ℤ) - z.val)
      (hy : ((f y).val : ℤ) - (f x).val =
        ((f w).val : ℤ) - (f z).val) : x.val = z.val := by
    have h1 := gap x y hxy hz
    have h2 : w.val = z.val + p := by omega
    rw [edge x y h1, edge z w h2] at hy
    have h3 := mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
      (add_right_cancel hy)
    omega
  intro i j r t hij hrt hd
  have hi : i.val < j.val := hij
  have hr : r.val < t.val := hrt
  have hx : (j.val : ℤ) - i.val = (t.val : ℤ) - r.val :=
    congrArg Prod.fst hd
  have hy : ((f j).val : ℤ) - (f i).val =
      ((f t).val : ℤ) - (f r).val := congrArg Prod.snd hd
  have hx' : (j.val : ZMod p) - i.val = (t.val : ZMod p) - r.val := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ZMod p)) hx
  have hy' : ((f j).val : ZMod p) - (f i).val =
      ((f t).val : ZMod p) - (f r).val := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ZMod p)) hy
  have ht : (t.val : ZMod p) = (j.val : ZMod p) - i.val + r.val := by
    rw [hx', sub_add_cancel]
  rw [poly j, poly i, poly t, poly r, ht] at hy'
  have hprod : 2 * a * (((j.val : ZMod p) - i.val) *
      ((i.val : ZMod p) - r.val)) = 0 := by
    linear_combination hy'
  have hzero := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero htwo ha)
  have hir : i.val = r.val := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact uniqueGap i j r t hi (eq_of_sub_eq_zero h).symm hx hy
    · have he := eq_of_sub_eq_zero h
      rcases lt_trichotomy i.val r.val with hl | hl | hl
      · have hbad := uniqueGap i r j t hl he (by omega) (by omega)
        omega
      · exact hl
      · have hbad := uniqueGap r i t j hl he.symm (by omega) (by omega)
        omega
  exact ⟨Fin.ext hir, Fin.ext (by omega)⟩

lemma bounded_quadratic {p m : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hm : m ≤ p) (a c : ZMod p) (ha : a ≠ 0)
    (hb : ∀ i : Fin m, (a * (i.val : ZMod p) ^ 2 + c).val < m) :
    ∃ f : Fin m → Fin m, IsSonarSequence f := by
  let f : Fin m → Fin m := fun i =>
    ⟨(a * (i.val : ZMod p) ^ 2 + c).val, hb i⟩
  refine ⟨f, quadratic_criterion hp (by omega) f a 0 c ha 0 ?_ ?_⟩
  · intro i
    simp [f]
  · intro i j h
    have := j.isLt
    omega

def liftedQuadVal (p i : ℕ) : ℕ :=
  if i = 0 ∨ i = p + 2 then p
  else (i * (i + p - 2)) % p

lemma liftedQuadVal_lt {p : ℕ} (hp : 0 < p) (i : ℕ) :
    liftedQuadVal p i < p + 1 := by
  unfold liftedQuadVal
  split
  · omega
  · exact Nat.lt_succ_of_lt (Nat.mod_lt _ hp)

def liftedQuadSeq (p : ℕ) (hp : 0 < p) : Fin (p + 3) → Fin (p + 1) :=
  fun i => ⟨liftedQuadVal p i.val, liftedQuadVal_lt hp i.val⟩

theorem isSonarSequence_liftedQuadSeq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSonarSequence (liftedQuadSeq p hp.pos) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let g : ℕ → ZMod p := fun x => (x : ZMod p) * ((x : ZMod p) - 2)
  have interior (x : ℕ) (hx : ¬ (x = 0 ∨ x = p + 2)) :
      liftedQuadVal p x = (g x).val := by
    rw [liftedQuadVal, if_neg hx]
    have he : ((x * (x + p - 2) : ℕ) : ZMod p) = g x := by
      rw [Nat.cast_mul, Nat.cast_sub (show 2 ≤ x + p by omega)]
      simp [g]
    rw [← he, ZMod.val_natCast]
  have poly (x : ℕ) : (liftedQuadVal p x : ZMod p) = g x := by
    by_cases hx : x = 0 ∨ x = p + 2
    · rw [liftedQuadVal, if_pos hx]
      rcases hx with rfl | rfl <;> simp [g]
    · rw [interior x hx, ZMod.natCast_zmod_val]
  have f0 : liftedQuadVal p 0 = p := by simp [liftedQuadVal]
  have fe : liftedQuadVal p (p + 2) = p := by simp [liftedQuadVal]
  have f2 : liftedQuadVal p 2 = 0 := by
    rw [interior 2 (by omega)]
    simp [g]
  have fp : liftedQuadVal p p = 0 := by
    rw [interior p (by omega)]
    simp [g]
  have f1 : liftedQuadVal p (1 + p) = liftedQuadVal p 1 := by
    rw [interior (1 + p) (by omega), interior 1 (by omega)]
    simp [g]
  refine quadratic_criterion hp3 le_rfl (liftedQuadSeq p hp.pos)
    1 (-2) 0 one_ne_zero 0 ?_ ?_
  · intro i
    change (liftedQuadVal p i.val : ZMod p) = _
    rw [poly]
    unfold g
    ring
  · intro i j h
    change (liftedQuadVal p j.val : ℤ) - liftedQuadVal p i.val = _
    have hj := j.isLt
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rw [h]
    rcases hcases with hi | hi | hi
    · rw [hi, Nat.zero_add, fp, f0]
      norm_num <;> ring
    · rw [hi, f1]
      norm_num
    · rw [hi, Nat.add_comm 2 p, fe, f2]
      norm_num <;> ring

lemma right_window {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hlo : p ≤ m) (hhi : m ≤ p + 3) :
    ∃ f : Fin m → Fin m, IsSonarSequence f := by
  by_cases h : m = p
  · subst m
    letI : Fact p.Prime := ⟨hp⟩
    exact bounded_quadratic hp3 le_rfl 1 0 one_ne_zero
      (fun _ => ZMod.val_lt _)
  · have hw : p + 1 ≤ m := by omega
    exact ⟨_, isSonarSequence_weaken hw _
      (isSonarSequence_truncate hhi _
        (isSonarSequence_liftedQuadSeq hp (by omega)))⟩

def HasRoot {p : ℕ} (x : ZMod p) : Prop :=
  ∃ y : ZMod p, y ^ 2 = x

lemma root_exclusion {p : ℕ} [Fact p.Prime] {a y : ZMod p}
    (ha : ¬ HasRoot a) (hy : y ≠ 0) : ¬ HasRoot (a * y ^ 2) := by
  rintro ⟨x, hx⟩
  apply ha
  refine ⟨x / y, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
  exact hx

lemma root_mul {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    HasRoot (a * b) ↔ (HasRoot a ↔ HasRoot b) := by
  have cancel (x y : ZMod p) (hx : x ≠ 0) (hs : HasRoot x)
      (h : HasRoot (x * y)) : HasRoot y := by
    obtain ⟨r, rfl⟩ := hs
    have hr : r ≠ 0 := by intro he; simp [he] at hx
    by_contra hn
    rw [mul_comm] at h
    exact root_exclusion hn hr h
  constructor
  · intro h
    exact ⟨fun h' => cancel a b ha h' h,
      fun h' => cancel b a hb h' (by rw [mul_comm]; exact h)⟩
  intro h
  by_cases hs : HasRoot a
  · obtain ⟨s, ht⟩ := h.mp hs
    obtain ⟨r, hr⟩ := hs
    exact ⟨r * s, by rw [mul_pow, hr, ht]⟩
  have hn : ¬ HasRoot b := fun h' => hs (h.mpr h')
  let T : ZMod p → ZMod p := fun x =>
    if x.val ≤ (-x).val then x ^ 2 else a * x ^ 2
  have hinj : Function.Injective T := by
    intro x y he
    unfold T at he
    by_cases hx : x.val ≤ (-x).val <;> by_cases hy : y.val ≤ (-y).val
    · rw [if_pos hx, if_pos hy] at he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h' | h'
      · exact h'
      · subst x
        rw [neg_neg] at hx
        have hv := le_antisymm hx hy
        simpa only [ZMod.natCast_zmod_val] using
          congrArg (fun n : ℕ => (n : ZMod p)) hv
    · rw [if_pos hx, if_neg hy] at he
      have hy0 : y ≠ 0 := by intro h'; simp [h'] at hy
      exact False.elim (root_exclusion hs hy0 ⟨x, he⟩)
    · rw [if_neg hx, if_pos hy] at he
      have hx0 : x ≠ 0 := by intro h'; simp [h'] at hx
      exact False.elim (root_exclusion hs hx0 ⟨y, he.symm⟩)
    · rw [if_neg hx, if_neg hy] at he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha he) with h' | h'
      · exact h'
      · subst x
        rw [neg_neg] at hx
        omega
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hinj b
  unfold T at hz
  split at hz
  · exact False.elim (hn ⟨z, hz⟩)
  · exact ⟨a * z, by rw [← hz]; ring⟩

lemma four_progression (C : ℕ → Prop)
    (sq : ∀ i : ℕ, C (i * i))
    (mul : ∀ i j : ℕ, 0 < i ∧ i ≤ 34 → 0 < j ∧ j ≤ 34 →
      (C (i * j) ↔ (C i ↔ C j))) :
    ∃ x d : ℕ, (0 < x ∧ 0 < d ∧ x + 3 * d ≤ 34) ∧
      (C (x + d) ↔ C x) ∧ (C (x + 2 * d) ↔ C x) ∧
      (C (x + 3 * d) ↔ C x) := by
  have h1 : C 1 := sq 1
  have h4 : C 4 := sq 2
  have h9 : C 9 := sq 3
  have h16 : C 16 := sq 4
  have h25 : C 25 := sq 5
  have h6 : C 6 ↔ (C 2 ↔ C 3) := mul 2 3 (by decide) (by decide)
  have h8 : C 8 ↔ (C 2 ↔ C 4) := mul 2 4 (by decide) (by decide)
  have h10 : C 10 ↔ (C 2 ↔ C 5) := mul 2 5 (by decide) (by decide)
  have h12 : C 12 ↔ (C 3 ↔ C 4) := mul 3 4 (by decide) (by decide)
  have h15 : C 15 ↔ (C 3 ↔ C 5) := mul 3 5 (by decide) (by decide)
  have h18 : C 18 ↔ (C 2 ↔ C 9) := mul 2 9 (by decide) (by decide)
  have h24 : C 24 ↔ (C 3 ↔ C 8) := mul 3 8 (by decide) (by decide)
  have h34 : C 34 ↔ (C 2 ↔ C 17) := mul 2 17 (by decide) (by decide)
  by_contra hn
  have bad (x d : ℕ) (h : 0 < x ∧ 0 < d ∧ x + 3 * d ≤ 34) :
      ¬ ((C (x + d) ↔ C x) ∧ (C (x + 2 * d) ↔ C x) ∧
        (C (x + 3 * d) ↔ C x)) := fun he => hn ⟨x, d, h, he⟩
  have b1 := bad 1 8 (by decide)
  have b2 := bad 1 1 (by decide)
  have b3 := bad 3 7 (by decide)
  have b4 := bad 1 3 (by decide)
  have b5 := bad 2 3 (by decide)
  have b6 := bad 3 4 (by decide)
  have b7 := bad 1 2 (by decide)
  have b8 := bad 5 1 (by decide)
  have b9 := bad 1 4 (by decide)
  have b10 := bad 8 5 (by decide)
  have b11 := bad 1 11 (by decide)
  have b12 := bad 1 5 (by decide)
  have b13 := bad 2 5 (by decide)
  have b14 := bad 4 1 (by decide)
  clear bad hn sq mul
  norm_num at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  grind only

/-- Four omitted consecutive residues suffice below every prime greater than 34. -/
theorem sonar_sequence_extended_window {p m : ℕ} (hp : p.Prime)
    (hp35 : 35 ≤ p) (hlo : p ≤ m + 4) (hhi : m ≤ p + 3) :
    ∃ f : Fin m → Fin m, IsSonarSequence f := by
  by_cases hm : p ≤ m
  · exact right_window hp (by omega) hm hhi
  letI : Fact p.Prime := ⟨hp⟩
  let C : ℕ → Prop := fun x => HasRoot (x : ZMod p)
  have sq (i : ℕ) : C (i * i) := by
    exact ⟨(i : ZMod p), by rw [Nat.cast_mul, pow_two]⟩
  have mul (i j : ℕ) (hi : 0 < i ∧ i ≤ 34) (hj : 0 < j ∧ j ≤ 34) :
      C (i * j) ↔ (C i ↔ C j) := by
    unfold C
    rw [Nat.cast_mul]
    exact root_mul (cast_ne_zero i (by omega)) (cast_ne_zero j (by omega))
  obtain ⟨x, d, ⟨hx, hd, hxd⟩, h1, h2, h3⟩ := four_progression C sq mul
  have hd0 := cast_ne_zero (p := p) d (by omega)
  have hex : ∃ u : ZMod p, ¬ HasRoot u := by
    by_contra hn
    have sur : Function.Surjective (fun z : ZMod p => z ^ 2) := by
      intro y
      by_contra hy
      exact hn ⟨y, hy⟩
    let g : ZMod p → ZMod p := fun y => Classical.choose (sur y)
    have hg (y : ZMod p) : (g y) ^ 2 = y :=
      Classical.choose_spec (sur y)
    have ginj : Function.Injective g := by
      intro x y hxy
      calc
        x = (g x) ^ 2 := (hg x).symm
        _ = (g y) ^ 2 := by rw [hxy]
        _ = y := hg y
    have gl (y : ZMod p) : g (y ^ 2) = y := by
      obtain ⟨x, rfl⟩ := Finite.surjective_of_injective ginj y
      rw [hg]
    have he : (1 : ZMod p) = -1 := by
      calc
        (1 : ZMod p) = g (1 ^ 2) := (gl 1).symm
        _ = g ((-1) ^ 2) := congrArg g (by ring)
        _ = -1 := gl (-1)
    have hn2 : (2 : ZMod p) ≠ 0 := by
      simpa using cast_ne_zero (p := p) 2 (by omega)
    apply hn2
    linear_combination he
  have avoid : ∃ u : ZMod p, u ≠ 0 ∧
      ∀ t : ℕ, 0 < t → t < p → (C t ↔ C x) →
        ∀ y : ZMod p, u * y ^ 2 ≠ (t : ZMod p) := by
    by_cases hc : C x
    · obtain ⟨u, hu⟩ := hex
      have hu0 : u ≠ 0 := by
        intro he
        exact hu ⟨0, by rw [he]; ring⟩
      refine ⟨u, hu0, ?_⟩
      intro t ht htp he y hy
      have hy0 : y ≠ 0 := by
        intro hz
        subst y
        have ht0 := cast_ne_zero (p := p) t ⟨ht, htp⟩
        simp at hy
        exact ht0 hy.symm
      apply root_exclusion hu hy0
      rw [hy]
      exact he.mpr hc
    · refine ⟨1, one_ne_zero, ?_⟩
      intro t _ _ he y hy
      rw [one_mul] at hy
      exact hc (he.mp ⟨y, hy⟩)
  obtain ⟨u, hu, hav⟩ := avoid
  let a := u / (d : ZMod p)
  let c := -(x : ZMod p) / (d : ZMod p) - 4
  refine bounded_quadratic (p := p) (by omega) (by omega) a c
    (div_ne_zero hu hd0) ?_
  intro i
  let z := a * (i.val : ZMod p) ^ 2 + c
  change z.val < m
  by_contra hn
  have hlt := ZMod.val_lt z
  let r := z.val + 4 - p
  have hr : z.val + 4 = p + r := by omega
  have hr3 : r ≤ 3 := by omega
  have hzr : z + 4 = (r : ZMod p) := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) hr
  have hrd := Nat.mul_le_mul_right d hr3
  have he : C (x + r * d) ↔ C x := by
    interval_cases r
    · simp
    · simpa using h1
    · exact h2
    · exact h3
  apply hav (x + r * d) (by omega) (by omega) he (i.val : ZMod p)
  rw [Nat.cast_add, Nat.cast_mul, ← hzr]
  dsimp only [z, a, c]
  field_simp [hd0] <;> ring

end SonarSequences
