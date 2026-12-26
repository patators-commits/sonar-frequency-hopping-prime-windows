module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic

@[expose] public section

namespace SonarSequences

def displacement {m n : ℕ} (f : Fin n → Fin m) (i j : Fin n) : ℤ × ℤ :=
  ((j.val : ℤ) - i.val, ((f j).val : ℤ) - (f i).val)

def IsSonarSequence {m n : ℕ} (f : Fin n → Fin m) : Prop :=
  ∀ i j k l : Fin n, i < j → k < l →
    displacement f i j = displacement f k l → i = k ∧ j = l

end SonarSequences

namespace SonarSequences

theorem isSonarSequence_truncate {m n k : ℕ} (hkn : k ≤ n) (f : Fin n → Fin m)
    (hf : IsSonarSequence f) :
    IsSonarSequence (fun i : Fin k => f ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩) := by
  sorry

theorem isSonarSequence_weaken {m m' n : ℕ} (hm : m ≤ m') (f : Fin n → Fin m)
    (hf : IsSonarSequence f) :
    IsSonarSequence (fun i : Fin n =>
      (⟨(f i).val, lt_of_lt_of_le (f i).isLt hm⟩ : Fin m')) := by
  sorry

theorem sonar_sequence_extended_window {p m : ℕ} (hp : p.Prime)
    (hp35 : 35 ≤ p) (hlo : p ≤ m + 4) (hhi : m ≤ p + 3) :
    ∃ f : Fin m → Fin m, IsSonarSequence f := by
  sorry

end SonarSequences
