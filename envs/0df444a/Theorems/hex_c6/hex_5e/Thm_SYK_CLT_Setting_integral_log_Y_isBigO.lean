-- Prove2me | Theorems.hex_c6.hex_5e.Thm_SYK_CLT_Setting_integral_log_Y_isBigO
-- name    : SYK.CLT.Setting.integral_log_Y_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:21.190583+00:00
-- url     : https://prove2.me/theorems/c65e1193-4408-51cd-b883-98c7013a231e
-- title:
--   Setting: integral log Y is Big O
-- statement:
--   The explicit expected-logarithm error in `thm:free-energy-clt`.
--   For each fixed nonzero high-temperature real `β`,
--   `E[log Y_N] = O(N^(-2a))`, with `a = q/2 - 1`.
--   The annealed proposition is an explicit input; the constant need not be
--   uniform in `β`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L355-L424
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L355-L424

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

theorem SYK.CLT.Setting.integral_log_Y_isBigO {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      (fun n => ∫ g, Real.log (S.Y β n g)
        ∂standardGaussianMeasure (S.N n) q) =O[atTop]
        (fun n => ((S.N n : ℝ) ^ (2 * (q / 2 - 1)))⁻¹) := by sorry
