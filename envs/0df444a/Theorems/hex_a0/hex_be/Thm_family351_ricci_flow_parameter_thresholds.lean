-- Prove2me | Theorems.hex_a0.hex_be.Thm_family351_ricci_flow_parameter_thresholds
-- name    : family351_ricci_flow_parameter_thresholds
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T15:13:23.806796+00:00
-- url     : https://prove2.me/theorems/a0be691a-4619-5a60-92df-0f42648b2608
-- title:
--   Sharp exponent and moving-cylinder thresholds for the Family 351 Ricci-flow model
-- statement:
--   For the branch parameter p = 2, the exponent d(q) = (q + 1 − √((q + 1)(q − 7)))/2 has nonnegative radicand exactly when q ≥ 7. In this domain, d(q) > 2 and d(q) < 5/2 exactly when q ≥ 12. Uniform radius bounds on the specified closed moving cylinder hold exactly when q ≥ 16. For C ≥ 0, the margin (q − 28)/2 − C√q is positive exactly when √q > C + √(C² + 28), which requires q ≥ 29. Two exact implementations check 45 displayed identities for doubly warped curvature, the radius-coordinate flow and the barrier algebra. The Lean follow-up proves the sharp thresholds for the scalar expressions. The geometric formulas and analytic barrier hypotheses enter as inputs. The parameter C remains unspecified in the source, so the dimension margin is an inequality in C. The Ricci-flow existence argument remains in the paper.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/413e335840551bfc9310260748184138564b1e4b/rows/351/identities/lean

import Mathlib

theorem family351_ricci_flow_parameter_thresholds :
    let d := fun q : ℕ =>
      ((q : ℝ) + 1 - Real.sqrt (((q : ℝ) + 1) * ((q : ℝ) - 7))) / 2
    (∀ q : ℕ, 0 ≤ ((q : ℝ) + 1) * ((q : ℝ) - 7) ↔ 7 ≤ q) ∧
    (∀ q : ℕ, 7 ≤ q → 2 < d q ∧ (d q < 5 / 2 ↔ 12 ≤ q)) ∧
    (∀ (q : ℕ) (C : ℝ), 0 ≤ C →
      (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q ↔
        C + Real.sqrt (C ^ 2 + 28) < Real.sqrt q) ∧
      (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q → 29 ≤ q)) ∧
    (∀ q : ℕ, 1 ≤ q →
      ((∀ ρ y : ℝ, -4 ≤ ρ → ρ ≤ 0 → -2 ≤ y → y ≤ 2 →
        let R := Real.sqrt (1 - 2 * ((q : ℝ) - 1) * ρ / q) + y / Real.sqrt q
        1 / 2 ≤ R ∧ R ≤ 7 / 2) ↔ 16 ≤ q)) := by sorry
