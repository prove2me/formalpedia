-- Prove2me | Theorems.hex_62.hex_f0.Thm_SYK_CLT_Setting_sum_higherChaosProjection_le_exp_moment
-- name    : SYK.CLT.Setting.sum_higherChaosProjection_le_exp_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:02.321021+00:00
-- url     : https://prove2.me/theorems/62f0ef43-8b1a-5753-9d40-f36f88ee5a82
-- title:
--   Setting: sum higher Chaos Projection le exp moment
-- statement:
--   A finite higher-chaos tail is bounded by the exponential third moment of
--   the Rademacher chaos, as in `eq:all-higher-chaoses-at-once`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L122-L181
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L122-L181

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.sum_higherChaosProjection_le_exp_moment
    {q : ℕ} (S : Setting q) (β : ℝ) (n m : ℕ) :
    (∑ k ∈ Finset.range m,
      ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) ≤
      ((β ^ 2 * couplingScale (S.params n) ^ 2) ^ 3 / 6) *
        Rademacher.radE (S.N n) (fun ε =>
          |Rademacher.chaos (S.N n) q ε| ^ 3 *
            Real.exp ((β ^ 2 * couplingScale (S.params n) ^ 2) *
              |Rademacher.chaos (S.N n) q ε|)) := by sorry
