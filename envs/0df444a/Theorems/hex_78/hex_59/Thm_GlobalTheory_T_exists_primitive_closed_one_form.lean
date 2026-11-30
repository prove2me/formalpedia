-- Prove2me | Theorems.hex_78.hex_59.Thm_GlobalTheory_T_exists_primitive_closed_one_form
-- name    : GlobalTheory.T.exists_primitive_closed_one_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:31:28.998008+00:00
-- url     : https://prove2.me/theorems/785976d3-618a-4575-848c-bb2172977c4a
-- title:
--   T: exists primitive closed one form
-- statement:
--   The T construction uses the exists primitive closed one form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneFormStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveClosedOneFormStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ce.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneForm
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_primitive_closed_one_form : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set V} (w₁ : V → V →L[ℝ] ℂ), IsOpen U → SimplyConnectedSpace U → ContDiffOn ℝ 1 w₁ U → (∀ a ∈ U, ∀ x y : V, fderiv ℝ w₁ a x y = fderiv ℝ w₁ a y x) → ∃ F : V → ℂ, ∀ a ∈ U, HasFDerivAt F (w₁ a) a := by sorry
