-- Prove2me | Theorems.hex_b8.hex_6e.Thm_SYK_CLT_Setting_norm_sq_hermiteDegreeProjection_le_even_sum
-- name    : SYK.CLT.Setting.norm_sq_hermiteDegreeProjection_le_even_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:55.736134+00:00
-- url     : https://prove2.me/theorems/b86ef491-6682-5cb5-abb0-5e3f6e1391b0
-- title:
--   Setting: norm sq hermite Degree Projection le even sum
-- statement:
--   The Setting construction uses the norm sq hermite Degree Projection le even sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L61-L104
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L61-L104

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
open scoped Classical

theorem SYK.CLT.Setting.norm_sq_hermiteDegreeProjection_le_even_sum
    {q : ℕ} (S : Setting q) (β : ℝ) (n r : ℕ) :
    ‖hermiteDegreeProjection r (S.YGaussianLp β n)‖ ^ 2 ≤
      (β ^ 2 * couplingScale (S.params n) ^ 2) ^ r *
        ∑ α ∈ (multiIndicesOfDegree
          (ι := InteractionIndex (S.N n) q) r).filter IsEvenMultiIndex,
          (∏ I : InteractionIndex (S.N n) q, ((α I).factorial : ℝ))⁻¹ := by sorry
