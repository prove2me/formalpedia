-- Prove2me | Theorems.hex_75.hex_db.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colMat_mul_glEmbMat
-- name    : PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.colMat_mul_glEmbMat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:23.169393+00:00
-- url     : https://prove2.me/theorems/75db4102-c479-5d1d-a6eb-8ef9e76fc6c2
-- title:
--   Glue: col Mat mul gl Emb Mat
-- statement:
--   The Glue construction uses the col Mat mul gl Emb Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L238-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L238-L243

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

theorem PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.colMat_mul_glEmbMat (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (y : Fin n → k) :
    colMat k n y * glEmbMat k n A = colMat k n y := by sorry
