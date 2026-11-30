-- Prove2me | Theorems.hex_7e.hex_b3.Thm_SYK_CLT_Setting_higherChaosProjection_isLittleO
-- name    : SYK.CLT.Setting.higherChaosProjection_isLittleO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:10.484685+00:00
-- url     : https://prove2.me/theorems/7eb36a1a-afbb-5baf-937e-a94170582c9a
-- title:
--   Setting: higher Chaos Projection is Little O
-- statement:
--   The higher-degree Hermite projection norm sum is negligible at the
--   second-chaos variance scale.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L324-L333
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L324-L333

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

theorem SYK.CLT.Setting.higherChaosProjection_isLittleO {q : ℕ} (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      (fun n => ∑' k : ℕ,
        ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) =o[atTop]
        (fun n => (S.N n : ℝ) ^ (2 - (q : ℝ))) := by sorry
