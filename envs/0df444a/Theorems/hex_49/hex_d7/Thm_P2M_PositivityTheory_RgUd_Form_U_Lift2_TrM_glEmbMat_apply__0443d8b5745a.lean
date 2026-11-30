-- Prove2me | Theorems.hex_49.hex_d7.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_glEmbMat_apply__0443d8b5745a
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_glEmbMat_apply__0443d8b5745a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:07.943409+00:00
-- url     : https://prove2.me/theorems/49d70c3c-e4ec-5615-9e79-4e1e35906266
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Tr M gl Emb Mat apply  0443d8b5745a: P2 M Positivity Theory Rg Ud Form U Lift2 Tr M gl Emb Mat apply  0443d8b5745a
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Tr M gl Emb Mat apply  0443d8b5745a construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Tr M gl Emb Mat apply  0443d8b5745a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L39-L48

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

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_glEmbMat_apply__0443d8b5745a (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (i j : Fin (n + 1)) :
    glEmbMat k n A i j = if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else if i = j then 1 else 0 := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«TrM».«glEmbMat_apply'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_glEmbMat_apply__0443d8b5745a
