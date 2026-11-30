-- Prove2me | Theorems.hex_6a.hex_02.Thm_GlobalTheory_frobCmp_normSq
-- name    : GlobalTheory.frobCmp_normSq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:46:52.600947+00:00
-- url     : https://prove2.me/theorems/6a02f8cd-fff3-4133-8934-197c449f6ff2
-- title:
--   Global Theory: frob Cmp norm Sq
-- statement:
--   The Global Theory construction uses the frob Cmp norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusStrictLowerComparisonNearIdentity.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusStrictLowerComparisonNearIdentity.lean#L7-L11

import Mathlib
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Frobenius
open GlobalTheory

theorem GlobalTheory.frobCmp_normSq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by sorry
