-- Simple Lean 4 proofs to get started!
-- Open this file in `hx` on the left, and run `lean-tui` on the right.

-- 1. Basic propositional logic: modus ponens
theorem modus_ponens (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  exact hpq hp

-- 2. Conjunction commutativity
theorem and_comm_example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  constructor
  · exact h.2
  · exact h.1

-- 3. Natural number addition: 0 + n = n
theorem zero_add_example (n : Nat) : 0 + n = n := by
  simp

-- 4. A small induction proof
theorem add_zero_example (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

-- 5. Your turn! Try proving this one:
theorem imp_trans (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro hp
  exact hqr (hpq hp)
