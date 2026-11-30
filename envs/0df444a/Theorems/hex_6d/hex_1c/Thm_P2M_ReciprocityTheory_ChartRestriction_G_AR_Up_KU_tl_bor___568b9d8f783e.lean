-- Prove2me | Theorems.hex_6d.hex_1c.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_tl_bor___568b9d8f783e
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_tl_bor___568b9d8f783e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:13:58.68613+00:00
-- url     : https://prove2.me/theorems/6d1ce699-004b-504b-a164-d1a1559ac0a4
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up KU tl bor   568b9d8f783e: P2 M Reciprocity Theory Chart Restriction G AR Up KU tl bor   568b9d8f783e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up KU tl bor   568b9d8f783e construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up KU tl bor   568b9d8f783e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/KaUnfoldPfA.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/KaUnfoldPfA.lean#L103-L112

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_92.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfC
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.KU
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Matrix
open scoped ENNReal ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_tl_bor___568b9d8f783e (X : Data E r) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (τ : X.Ψ) :
    (tl X (mat b τ)).toBlocks₂₂.det ≠ 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«KU».«tl_bor₂₂» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_tl_bor___568b9d8f783e
