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
