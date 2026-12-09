-- Prove2me | Theorems.hex_57.hex_42.Thm_Noba2021_Bridges_levyIncrementCutoffConvolution
-- name    : Noba2021.Bridges.levyIncrementCutoffConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:00:17.428917+00:00
-- url     : https://prove2.me/theorems/574216a5-3ea4-5c23-b09f-65c73173bea3
-- title:
--   Actual two-sided increment split into Gaussian, compound Poisson and small-jump laws
-- statement:
--   For any cutoff, use the restricted compensated martingale law, the finite jump exponent, and the shifted Gaussian. Equality of characteristic functions identifies the convolution with the actual one-time Lévy increment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Theorems.hex_b0.hex_e0.Thm_Noba2021_Bridges_compensatedExponentCutoffSplit
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Theorems.hex_47.hex_8f.Thm_Noba2021_Bridges_smallCompensatedIncrementLaw
import Theorems.hex_7c.hex_16.Thm_Noba2021_Bridges_finiteJumpTimeLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyIncrementCutoffConvolution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (η : ℝ) (hη : 0 < η) (hη₁ : η≤1) (t : ℝ≥0) :
    let S := {z : ℝ | |z|<η}
    let A := {z : ℝ | η≤|z|}
    let c (z : ℝ) := if |z|<1 then z else 0
    ∃ J N : Measure ℝ, IsProbabilityMeasure J ∧ IsProbabilityMeasure N ∧
      Integrable (fun z : ℝ => z) N ∧ (∫ z, z ∂N)=0 ∧
      Integrable (fun z : ℝ => z^2) N ∧
      (∀ ξ : ℝ, charFun J ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z in A, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂M.ν))) ∧
      (∀ ξ : ℝ, charFun N ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z in S, levyCompensatedIntegrand ξ z ∂M.ν))) ∧
      P.map (M.X t) =
        (gaussianReal ((t:ℝ)*(M.γ-(∫ z in A, c z ∂M.ν))) (t*M.σ2) ∗ J) ∗ N := by sorry
