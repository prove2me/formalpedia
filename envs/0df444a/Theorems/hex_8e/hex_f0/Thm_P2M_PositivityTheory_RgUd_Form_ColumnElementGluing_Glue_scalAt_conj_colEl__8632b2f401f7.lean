-- Prove2me | Theorems.hex_8e.hex_f0.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_conj_colEl__8632b2f401f7
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_conj_colEl__8632b2f401f7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:46:57.422032+00:00
-- url     : https://prove2.me/theorems/8ef023ef-77a7-557e-9d68-6e480f2d5fa1
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At conj col El  8632b2f401f7: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At conj col El  8632b2f401f7
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At conj col El  8632b2f401f7 construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue scal At conj col El  8632b2f401f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L262-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L262-L269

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

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_conj_colEl__8632b2f401f7 {m N : ℕ} (h : m + 2 ≤ N) (z : kˣ) (x : Fin (m + 1) → k) :
    scalAt k (m + 1) N (by omega) z * colEl k m N h x * (scalAt k (m + 1) N (by omega) z)⁻¹ =
      colEl k m N h ((z : k) • x) := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«scalAt_conj_colEl'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_scalAt_conj_colEl__8632b2f401f7
