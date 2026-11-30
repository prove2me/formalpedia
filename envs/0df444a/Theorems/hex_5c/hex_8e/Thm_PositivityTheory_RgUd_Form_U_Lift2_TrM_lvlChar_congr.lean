-- Prove2me | Theorems.hex_5c.hex_8e.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_lvlChar_congr
-- name    : PositivityTheory.RgUd.Form.U.Lift2.TrM.lvlChar_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:48:14.76321+00:00
-- url     : https://prove2.me/theorems/5c8eef6c-861b-5f0e-94d1-fb534a03751e
-- title:
--   Tr M: lvl Char congr
-- statement:
--   The Tr M construction uses the lvl Char congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L283-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L283-L289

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Lift2.TrM.lvlChar_congr (ψ : AddChar k Circle) (N n : ℕ) (u u' : derUnip k N n)
    (h : ∀ r c : Fin N, n - 1 ≤ (r : ℕ) →
      ((u : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) r c = ((u' : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) r c) :
    lvlChar k ψ N n u = lvlChar k ψ N n u' := by sorry
