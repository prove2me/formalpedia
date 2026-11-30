-- Prove2me | Theorems.hex_6e.hex_09.Thm_SYK_CLT_Setting_higherChaosRemainderLp_norm_sq
-- name    : SYK.CLT.Setting.higherChaosRemainderLp_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:21.878811+00:00
-- url     : https://prove2.me/theorems/6e099e78-fc83-5a45-834f-292b10af40f4
-- title:
--   Setting: higher Chaos Remainder Lp norm sq
-- statement:
--   Parseval identity for the higher-chaos remainder.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L62-L76
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L62-L76

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.higherChaosRemainderLp_norm_sq {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    ‖S.higherChaosRemainderLp β n‖ ^ 2 =
      ∑' k : ℕ,
        ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2 := by sorry
