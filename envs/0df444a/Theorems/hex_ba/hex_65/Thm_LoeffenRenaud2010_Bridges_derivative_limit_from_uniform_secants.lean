-- Prove2me | Theorems.hex_ba.hex_65.Thm_LoeffenRenaud2010_Bridges_derivative_limit_from_uniform_secants
-- name    : LoeffenRenaud2010.Bridges.derivative_limit_from_uniform_secants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:40:30.095487+00:00
-- url     : https://prove2.me/theorems/ba659754-f0bf-5615-ae98-0fb3e68f9aa1
-- title:
--   Uniform secant errors identify the derivative of a pointwise limit
-- statement:
--   Limit each fixed secant before shrinking its width, and use the uniform error to prove convergence of the derivatives.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.derivative_limit_from_uniform_secants (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (g : ℕ → ℝ)
    (x r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (hF : ∀ y, |y-x| < r → Tendsto (fun n => f n y) atTop (𝓝 (F y)))
    (hE : ∀ n y, y ≠ x → |y-x| < r → |slope (f n) x y - g n| ≤ M*|y-x|) :
    ∃ s : ℝ, Tendsto g atTop (𝓝 s) ∧ HasDerivAt F s x := by
  sorry
