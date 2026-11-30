-- Prove2me | Theorems.hex_78.hex_2e.Thm_PositivityTheory_RgUd_Form_U_Lift2_mem_perp
-- name    : PositivityTheory.RgUd.Form.U.Lift2.mem_perp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:42:56.586743+00:00
-- url     : https://prove2.me/theorems/782ed9c4-4b05-5759-92f0-6eec2da63708
-- title:
--   Lift2: mem perp
-- statement:
--   The Lift2 construction uses the mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/SmoothCol.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/SmoothCol.lean#L28-L29

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_d4.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_SmoothCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Lift2.mem_perp (ψ : AddChar k Circle) {n : ℕ} (A : AddSubgroup (Fin n → k)) (ξ : Fin n → k) :
    ξ ∈ perp ψ A ↔ ∀ a ∈ A, ψ (ξ ⬝ᵥ a) = 1 := by sorry
