-- Prove2me | Theorems.hex_cf.hex_00.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_symp_smul
-- name    : GlobalTheory.Proof.flat_form_mul_pull_zero_section.symp_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:47.008286+00:00
-- url     : https://prove2.me/theorems/cf008fb4-e159-53c8-8edc-05783c069530
-- title:
--   flat form mul pull zero section: symp smul
-- statement:
--   The flat form mul pull zero section construction uses the symp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormMulPullZeroSection.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormMulPullZeroSection.lean#L18-L21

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

theorem GlobalTheory.Proof.flat_form_mul_pull_zero_section.symp_smul (c : ℝ) (w : Fin 2 → Fl g) : symp g (fun i => c • w i) = c ^ 2 * symp g w := by sorry
