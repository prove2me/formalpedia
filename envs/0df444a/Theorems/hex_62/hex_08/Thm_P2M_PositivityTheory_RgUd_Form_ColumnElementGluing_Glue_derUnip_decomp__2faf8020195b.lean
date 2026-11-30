-- Prove2me | Theorems.hex_62.hex_08.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_derUnip_decomp__2faf8020195b
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_derUnip_decomp__2faf8020195b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:27.591501+00:00
-- url     : https://prove2.me/theorems/6208d96d-60f2-52fc-9182-7088e167b263
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue der Unip decomp  2faf8020195b: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue der Unip decomp  2faf8020195b
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue der Unip decomp  2faf8020195b construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue der Unip decomp  2faf8020195b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L311-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L311-L349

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

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_derUnip_decomp__2faf8020195b (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) (u : derUnip k N (m + 1)) :
    ∃ (x : Fin (m + 1) → k) (u' : derUnip k N (m + 2)), (u : GL (Fin N) k) = colEl k m N h x * u' ∧
      lvlChar k ψ N (m + 1) u = Circle.toUnits (ψ (xi0 k m ⬝ᵥ x)) * lvlChar k ψ N (m + 2) u' := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«derUnip_decomp'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_derUnip_decomp__2faf8020195b
