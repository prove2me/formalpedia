-- Prove2me | Theorems.hex_ac.hex_ac.Thm_SYK_CLT_Setting_logFluctuation_clt
-- name    : SYK.CLT.Setting.logFluctuation_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:31.446652+00:00
-- url     : https://prove2.me/theorems/acac2d2e-967d-5e71-81ce-098191c20363
-- title:
--   Setting: log Fluctuation clt
-- statement:
--   The centered log partition function has the same Gaussian limit as the
--   relative partition function.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L521-L563
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L521-L563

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

theorem SYK.CLT.Setting.logFluctuation_clt {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      TendstoInDistribution (S.logFluctuation β) atTop (fun x : ℝ => x)
        (fun n => standardGaussianMeasure (S.N n) q)
        (gaussianReal 0 (limitVariance q hFE.ℓ β)) := by sorry
