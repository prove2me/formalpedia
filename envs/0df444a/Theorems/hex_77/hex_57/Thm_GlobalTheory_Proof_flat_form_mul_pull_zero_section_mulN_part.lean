-- Prove2me | Theorems.hex_77.hex_57.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_mulN_part
-- name    : GlobalTheory.Proof.flat_form_mul_pull_zero_section.mulN_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:06.769741+00:00
-- url     : https://prove2.me/theorems/77572c91-0452-4d90-9b61-ca7d087891ec
-- title:
--   flat form mul pull zero section: mul N part
-- statement:
--   The flat form mul pull zero section construction uses the mul N part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormMulPullZeroSection.lean#L50-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormMulPullZeroSection.lean#L50-L98

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection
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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.flat_form_mul_pull_zero_section
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.Proof.flat_form_mul_pull_zero_section.mulN_part (τ : E → Matrix (Fin g) (Fin g) ℂ) (n : ℤ) (P : Pt E g) :
    pull (mulN n) (om0 τ) P = ((n : ℝ) ^ 2) • om0 τ P := by sorry
