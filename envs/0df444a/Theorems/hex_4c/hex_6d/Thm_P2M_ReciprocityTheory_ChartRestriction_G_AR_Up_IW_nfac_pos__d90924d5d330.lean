-- Prove2me | Theorems.hex_4c.hex_6d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_nfac_pos__d90924d5d330
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_nfac_pos__d90924d5d330
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:13.002055+00:00
-- url     : https://prove2.me/theorems/4c6d9d1a-cedc-5938-8c14-611909a9e786
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up IW nfac pos  d90924d5d330: P2 M Reciprocity Theory Chart Restriction G AR Up IW nfac pos  d90924d5d330
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up IW nfac pos  d90924d5d330 construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up IW nfac pos  d90924d5d330 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfM.lean#L332-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfM.lean#L332-L335

import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_nfac_pos__d90924d5d330 (la : Wt X.Ψ r) {x : Frame X.Ψ r} (hx : x ∈ X.dom) : 0 < X.nfac la x := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«IW».«nfac_pos'» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_nfac_pos__d90924d5d330
