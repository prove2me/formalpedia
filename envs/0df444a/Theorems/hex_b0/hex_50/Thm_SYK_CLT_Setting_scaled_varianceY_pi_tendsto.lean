-- Prove2me | Theorems.hex_b0.hex_50.Thm_SYK_CLT_Setting_scaled_varianceY_pi_tendsto
-- name    : SYK.CLT.Setting.scaled_varianceY_pi_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:55.528025+00:00
-- url     : https://prove2.me/theorems/b0509169-c3d4-5929-9486-4b09da077cbe
-- title:
--   Setting: scaled variance Y pi tendsto
-- statement:
--   Under `AnnealedInput`, the scaled variance of Y_N on the product
--   coupling space tends to `limitVariance` for |β| below some positive radius.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticGaussianVariance.lean#L139-L166
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticGaussianVariance.lean#L139-L166

module
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.scaled_varianceY_pi_tendsto {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n ^ 2 *
        variance (fun g : InteractionIndex (S.N n) q → ℝ =>
          S.Y β n (WithLp.toLp 2 g))
          (gaussianCouplings (InteractionIndex (S.N n) q)))
        atTop (𝓝 (limitVariance q hFE.ℓ β : ℝ)) := by sorry
