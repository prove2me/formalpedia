-- Prove2me | Theorems.hex_a7.hex_be.Thm_SYK_CLT_Setting_Y_lt_half_le_moments
-- name    : SYK.CLT.Setting.Y_lt_half_le_moments
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:20.394076+00:00
-- url     : https://prove2.me/theorems/a7be792c-6d1d-5dea-a7cf-eaa23c438f66
-- title:
--   Setting: Y lt half le moments
-- statement:
--   The finite-size small-`Y` estimate on the measure used by the CLT theorem.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/EventBound.lean#L247-L266
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/EventBound.lean#L247-L266

module
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
public import Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.Y_lt_half_le_moments {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    (standardGaussianMeasure (S.N n) q).real
      {g | S.Y β n g < (1 / 2 : ℝ)} ≤
      3840 *
        (β * deriv (fun b => Real.log (S.meanZ b n)) β /
          Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))) ^ 4 +
        16 * ‖S.higherChaosRemainderLp β n‖ ^ 2 := by sorry
