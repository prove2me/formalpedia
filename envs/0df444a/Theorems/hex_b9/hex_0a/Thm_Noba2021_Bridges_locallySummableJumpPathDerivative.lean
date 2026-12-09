-- Prove2me | Theorems.hex_b9.hex_0a.Thm_Noba2021_Bridges_locallySummableJumpPathDerivative
-- name    : Noba2021.Bridges.locallySummableJumpPathDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:00.269999+00:00
-- url     : https://prove2.me/theorems/b90a8f27-a334-563b-84cc-ff9dca8acd08
-- title:
--   A locally absolutely summable jump path has the residual linear derivative almost everywhere
-- statement:
--   Localize jump times to a compact interval and apply singular Stieltjes differentiation to the signed jump series.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.locallySummableJumpPathDerivative (X g : ℝ≥0 → ℝ) (b : ℝ)
    (hg : ∀ T : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) T => |g s|))
    (hX : ∀ T : ℝ≥0, X T=b*(T:ℝ)+∑' s : Ioc (0:ℝ≥0) T,g s) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (0:ℝ) 1),
      HasDerivAt (fun t => X (Real.toNNReal t)) b t := by sorry
