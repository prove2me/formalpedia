-- Prove2me | Theorems.hex_bf.hex_0e.Thm_GlobalTheory_T_translation_preserves_flat_form
-- name    : GlobalTheory.T.translation_preserves_flat_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:21.911947+00:00
-- url     : https://prove2.me/theorems/bf0ebb7a-cf0b-4f90-be14-8cd21f8b7c58
-- title:
--   T: translation preserves flat form
-- statement:
--   The T construction uses the translation preserves flat form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatFormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatFormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.translation_preserves_flat_form : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ x : Fl g, DifferentiableOn ℂ (transl τ x) (cov B g) ∧ ∀ P ∈ cov B g, pull (transl τ x) (om0 τ) P = om0 τ P := by sorry
