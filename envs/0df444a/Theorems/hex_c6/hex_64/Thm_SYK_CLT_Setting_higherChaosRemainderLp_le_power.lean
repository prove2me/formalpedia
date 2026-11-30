-- Prove2me | Theorems.hex_c6.hex_64.Thm_SYK_CLT_Setting_higherChaosRemainderLp_le_power
-- name    : SYK.CLT.Setting.higherChaosRemainderLp_le_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:24.876713+00:00
-- url     : https://prove2.me/theorems/c6646084-d226-5194-9c03-3d4ae4de799f
-- title:
--   Setting: higher Chaos Remainder Lp le power
-- statement:
--   Uniform high-temperature `L²` bound for the actual remainder.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L79-L88
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L79-L88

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

theorem SYK.CLT.Setting.higherChaosRemainderLp_le_power {q : ℕ} (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∃ C : ℝ,
      ∀ β : ℝ, |β| < βq → ∀ n : ℕ,
        ‖S.higherChaosRemainderLp β n‖ ^ 2 ≤
          C * (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1)) := by sorry
