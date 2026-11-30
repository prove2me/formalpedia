-- Prove2me | Theorems.hex_74.hex_1a.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_glEmb_GL
-- name    : PositivityTheory.RgUd.Form.U.Lift2.TrM.det_glEmb_GL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:42:44.040621+00:00
-- url     : https://prove2.me/theorems/741a69dc-13d0-5e09-a8b7-fc2b75e331b3
-- title:
--   Tr M: det gl Emb GL
-- statement:
--   The Tr M construction uses the det gl Emb GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L138-L140

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k]

theorem PositivityTheory.RgUd.Form.U.Lift2.TrM.det_glEmb_GL (n : ℕ) (g : GL (Fin n) k) : GeneralLinearGroup.det (glEmb k n g) = GeneralLinearGroup.det g := by sorry
