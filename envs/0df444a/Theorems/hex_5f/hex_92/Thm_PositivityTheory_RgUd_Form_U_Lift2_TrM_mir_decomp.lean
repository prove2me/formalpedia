-- Prove2me | Theorems.hex_5f.hex_92.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_mir_decomp
-- name    : PositivityTheory.RgUd.Form.U.Lift2.TrM.mir_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:50:46.725747+00:00
-- url     : https://prove2.me/theorems/5f92b30b-c260-54ba-929a-ca8772162e42
-- title:
--   Tr M: mir decomp
-- statement:
--   The Tr M construction uses the mir decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L142-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L142-L164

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

theorem PositivityTheory.RgUd.Form.U.Lift2.TrM.mir_decomp (n : ℕ) (p : GL (Fin (n + 1)) k) (hp : p ∈ Mir k n) :
    ∃ (x : Fin n → k) (g : GL (Fin n) k), p = unip k n (Multiplicative.ofAdd x) * glEmb k n g := by sorry
