-- Prove2me | Theorems.hex_94.hex_bc.Thm_GlobalTheory_cycloSq_coeff_zero
-- name    : GlobalTheory.cycloSq_coeff_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:52.823822+00:00
-- url     : https://prove2.me/theorems/94bcc75d-336c-4121-8377-a0bf62e4d928
-- title:
--   Global Theory: cyclo Sq coeff zero
-- statement:
--   The Global Theory construction uses the cyclo Sq coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicSumNormSqEqOneSingleNonzero.lean#L108-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicSumNormSqEqOneSingleNonzero.lean#L108-L115

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclotomicSumNormSqEqOneSingleNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory

theorem GlobalTheory.cycloSq_coeff_zero {l : ℕ} (hl : 0 < l) (f : ℕ → ℤ) :
    cycloSqCoeff l f 0 = ∑ a ∈ Finset.range l, f a ^ 2 := by sorry
