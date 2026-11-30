-- Prove2me | Theorems.hex_ac.hex_ce.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_det_glEmb__9d90e2779bfc
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_det_glEmb__9d90e2779bfc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:49:48.323291+00:00
-- url     : https://prove2.me/theorems/acceb013-30d8-5b29-913a-81bf3609a4b6
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue det gl Emb  9d90e2779bfc: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue det gl Emb  9d90e2779bfc
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue det gl Emb  9d90e2779bfc construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue det gl Emb  9d90e2779bfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L97-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L97-L106

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.RgUd.Form.ColumnElementGluing.Glue

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_det_glEmb__9d90e2779bfc (n : ℕ) (g : GL (Fin n) k) :
    Matrix.GeneralLinearGroup.det (glEmb k n g) = Matrix.GeneralLinearGroup.det g := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«det_glEmb'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_det_glEmb__9d90e2779bfc
