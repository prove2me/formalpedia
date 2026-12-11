-- Prove2me | Theorems.hex_92.hex_32.Thm_family195_kummer_unit_minors_and_chern_threshold
-- name    : family195_kummer_unit_minors_and_chern_threshold
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T15:01:55.654731+00:00
-- url     : https://prove2.me/theorems/9232679b-1976-55c5-adbb-e1b8c2c41f99
-- title:
--   Unit minors and the exact Chern obstruction threshold in the Kummer branch model
-- statement:
--   The two integral valuation vectors at each node of the complete quadrangle and exceptional branch curves have a 2 × 2 minor of determinant ±1, for every omitted line. The resulting coefficient equations imply independence over any commutative ring. Given the stated Chern formulas, the obstruction margin is n³(n² − 40), positive precisely for integers n ≥ 7, and 3c₂ − K² = n³(n − 5)². The Lean proof concerns the integral branch-valuation model and the scalar Chern identities. The original ledger checks 34 items, including the incidence calculation in 720 line numberings and the obstruction algebra. The cover construction, Chern-number formulas, and geometric hypotheses are inputs of the numerical arguments. The ledger and Lean proof do not establish the nonexistence of small Cohen–Macaulay modules.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/c91449a7a6e625134c3ef19a6e897ac7a6cb7e0a/rows/195/chern/lean

import Mathlib
open scoped BigOperators

theorem family195_kummer_unit_minors_and_chern_threshold :
    let edges : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    let incident := fun (e : Fin 6) (v : Fin 4) => (edges e).1 == v || (edges e).2 == v
    let meets := fun (p q : Fin 6 ⊕ Fin 4) =>
      match p, q with
      | .inl e, .inl f => !(incident e (edges f).1 || incident e (edges f).2)
      | .inl e, .inr v => incident e v
      | .inr v, .inl e => incident e v
      | .inr _, .inr _ => false
    let order : (Fin 6 ⊕ Fin 4) → Fin 6 → ℤ := fun p f =>
      match p, f with
      | .inl e, f => if e = f then 1 else 0
      | .inr v, f => if incident f v then 1 else 0
    let val := fun d p i => order p i - order p d
    (∀ d p q, meets p q = true →
      (∃ i j : Fin 6, i ≠ d ∧ j ≠ d ∧
        let det := val d p i * val d q j - val d p j * val d q i
        det = 1 ∨ det = -1) ∧
      ∀ (R : Type) [CommRing R] (a b : R),
        (∀ i : Fin 6, a * (val d p i : R) + b * (val d q i : R) = 0) → a = 0 ∧ b = 0) ∧
    (∀ n : ℚ, 0 < n →
      let d := n ^ 5
      let k2 := 5 * d * (1 - 2 / n) ^ 2
      let c2 := d * (2 - 10 / n + 15 / n ^ 2)
      let h2 := 5 * d / n ^ 2
      k2 - 2 * c2 = n ^ 3 * (n ^ 2 - 10) ∧
      k2 - 2 * c2 - 6 * h2 = n ^ 3 * (n ^ 2 - 40) ∧
      3 * c2 - k2 = n ^ 3 * (n - 5) ^ 2) ∧
    (∀ n : ℕ, 0 < n → (0 < (n : ℚ) ^ 3 * ((n : ℚ) ^ 2 - 40) ↔ 7 ≤ n)) := by sorry
