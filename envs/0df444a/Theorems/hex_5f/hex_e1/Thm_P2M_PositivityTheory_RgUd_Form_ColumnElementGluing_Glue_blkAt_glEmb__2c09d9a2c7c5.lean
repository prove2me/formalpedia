-- Prove2me | Theorems.hex_5f.hex_e1.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_glEmb__2c09d9a2c7c5
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_glEmb__2c09d9a2c7c5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:42:33.715221+00:00
-- url     : https://prove2.me/theorems/5fe1e153-32e8-5a43-8da9-8cd5573b6828
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At gl Emb  2c09d9a2c7c5: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At gl Emb  2c09d9a2c7c5
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At gl Emb  2c09d9a2c7c5 construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue blk At gl Emb  2c09d9a2c7c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L108-L114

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

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_glEmb__2c09d9a2c7c5 {m N : ℕ} (h : m + 2 ≤ N) (g : GL (Fin (m + 1)) k) :
    blkAt k (m + 2) N h (glEmb k (m + 1) g) = blkAt k (m + 1) N (by omega) g := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«blkAt_glEmb'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_blkAt_glEmb__2c09d9a2c7c5
