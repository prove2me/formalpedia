-- Prove2me | Theorems.hex_aa.hex_be.Thm_NullConeGravity_product_state_null_defect
-- name    : NullConeGravity.product_state_null_defect
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:38:12.706138+00:00
-- url     : https://prove2.me/theorems/aabef40d-2294-51ff-8c07-089a6106b41e
-- title:
--   Product-state null defect of a connected filling in Chandrasekaran Eq. (5.73)
-- statement:
--   Given a connected state in a complete complex Hilbert space and an orthonormal product family, its mixed overlap coefficients are square summable. The squared norm of the difference from their product-state sum is the connected squared norm minus the sum of squared coefficients. The product series converges to the connected state exactly when those two squared norms agree.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E73

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Complex.BigOperators

theorem NullConeGravity.product_state_null_defect {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ι → H) (hq : Orthonormal ℂ q) (x : H) (N : ι → ℂ)
    (mixed : ∀ i, inner ℂ (q i) x = N i) :
    let y := ∑' i, N i • q i
    Summable (fun i => ‖N i‖ ^ 2) ∧
      HasSum (fun i => N i • q i) y ∧
      ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - (∑' i, ‖N i‖ ^ 2) ∧
      (HasSum (fun i => N i • q i) x ↔ ‖x‖ ^ 2 = ∑' i, ‖N i‖ ^ 2) := by
  sorry
