-- Prove2me | Theorems.hex_85.hex_ba.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_comm_blkAt__ef4a710ba1f6
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_comm_blkAt__ef4a710ba1f6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:49:43.385682+00:00
-- url     : https://prove2.me/theorems/85baeffb-bf7b-53ba-9a24-5fb6b97380ad
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At comm blk At  ef4a710ba1f6: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At comm blk At  ef4a710ba1f6
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At comm blk At  ef4a710ba1f6 construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At comm blk At  ef4a710ba1f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L271-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L271-L278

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

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_comm_blkAt__ef4a710ba1f6 {m N : ℕ} (h : m + 1 ≤ N) (z : kˣ) (g : GL (Fin (m + 1)) k) :
    scalAt k (m + 1) N h z * blkAt k (m + 1) N h g = blkAt k (m + 1) N h g * scalAt k (m + 1) N h z := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«scalAt_comm_blkAt'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_comm_blkAt__ef4a710ba1f6
