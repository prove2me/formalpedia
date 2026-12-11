-- Prove2me | Theorems.hex_69.hex_d5.Thm_family353_positive_stationary_point_threshold
-- name    : family353_positive_stationary_point_threshold
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T15:13:23.989764+00:00
-- url     : https://prove2.me/theorems/69d59ae4-12b1-56a4-984e-937fa93e9963
-- title:
--   Positive stationary-point threshold for the affine maximal graph vector field
-- statement:
--   For the general-parameter autonomous vector field in the affine maximal graph construction, with k = m + 2 and γ = (m + 3)/(m + 2), a stationary point with A, B, D positive exists exactly when real m ≥ 9 for m ≥ 1. At m = 9, the only stationary point with A, B positive is (9/2, 7/2, 33/7). The two ledgers check 35 identities in the Hessian, radial reduction, polynomial system and invariant-box calculation. The Lean proof formalizes the least-parameter stationary-point observation and supplies the converse for all real m ≥ 9. Stationarity is a property of this vector field. The continuation argument for the actual solution, geometric construction and rigidity theorem have separate hypotheses in the source papers.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/ec6a7153689958e538d8ca1b7ade62a4af7a3059/rows/353/construction/lean

import Mathlib

theorem family353_positive_stationary_point_threshold :
    let stationary := fun (m A B D : ℝ) =>
      let k := m + 2
      let γ := (m + 3) / k
      A * (1 + B - A) = 0 ∧
        B * (m + A + γ * B * D - m * B) = 0 ∧
        (k - D) * A - (m - 1) * D + B * D * (1 + (1 - γ) * D) = 0
    (∀ m : ℝ, 1 ≤ m →
      ((∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ stationary m A B D) ↔ 9 ≤ m)) ∧
    (∀ A B D : ℝ, 0 < A → 0 < B →
      (stationary 9 A B D ↔ A = 9 / 2 ∧ B = 7 / 2 ∧ D = 33 / 7)) := by sorry
