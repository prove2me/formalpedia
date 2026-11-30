-- Prove2me | Theorems.hex_4d.hex_85.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_glEmbMat_mul_colMat
-- name    : PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.glEmbMat_mul_colMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:27.386492+00:00
-- url     : https://prove2.me/theorems/4d85d341-57f6-5956-a4b3-4bba248bd15e
-- title:
--   Glue: gl Emb Mat mul col Mat
-- statement:
--   The Glue construction uses the gl Emb Mat mul col Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L231-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L231-L236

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

theorem PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.glEmbMat_mul_colMat (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (x : Fin n → k) :
    glEmbMat k n A * colMat k n x = colMat k n (A *ᵥ x) := by sorry
