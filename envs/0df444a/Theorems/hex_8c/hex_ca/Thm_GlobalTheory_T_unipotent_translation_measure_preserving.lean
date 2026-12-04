-- Prove2me | Theorems.hex_8c.hex_ca.Thm_GlobalTheory_T_unipotent_translation_measure_preserving
-- name    : GlobalTheory.T.unipotent_translation_measure_preserving
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:00.457885+00:00
-- url     : https://prove2.me/theorems/8cca4049-1906-528c-91e9-411e92ce4dd7
-- title:
--   T: unipotent translation measure preserving
-- statement:
--   The T construction uses the unipotent translation measure preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentTranslationMeasurePreservingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentTranslationMeasurePreservingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_79.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTranslationMeasurePreserving
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_39.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTranslationMeasurePreservingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotent_translation_measure_preserving : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (u : GL (Fin n) (Cinf E)), u ∈ GlobalTheory.SmGL.unipB (Cinf E) (Fin n) → ∃ τ : Vp E n ≃ᵐ Vp E n, MeasurePreserving τ volume volume ∧ ∀ t, nu (τ t) = nu t * (u : Matrix (Fin n) (Fin n) (Cinf E)) := by sorry
