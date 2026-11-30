-- Prove2me | Theorems.hex_4d.hex_2f.Thm_SYK_CLT_Setting_scaled_integral_logLinearError_tendsto_zero
-- name    : SYK.CLT.Setting.scaled_integral_logLinearError_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:26.432919+00:00
-- url     : https://prove2.me/theorems/4d2fa033-ab81-5865-9f6f-9a93c8313419
-- title:
--   Setting: scaled integral log Linear Error tendsto zero
-- statement:
--   At high temperature the mean logarithmic Taylor error vanishes on the
--   scale of the central limit theorem.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L428-L464
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L428-L464

module
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT

theorem SYK.CLT.Setting.scaled_integral_logLinearError_tendsto_zero {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n *
        (∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q))
        atTop (𝓝 0) := by sorry
