-- Prove2me | Theorems.hex_59.hex_b1.Thm_GlobalTheory_pow_idempotent_combination
-- name    : GlobalTheory.pow_idempotent_combination
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:40.064799+00:00
-- url     : https://prove2.me/theorems/59b149e4-fa5a-452c-b61e-7d429ab0e59a
-- title:
--   Global Theory: pow idempotent combination
-- statement:
--   The Global Theory construction uses the pow idempotent combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootOfUnitZeroDimensional.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootOfUnitZeroDimensional.lean#L6-L12

import Mathlib
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximal
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootOfUnitZeroDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.pow_idempotent_combination {R : Type} [CommRing R] {g : R} (hg : IsIdempotentElem g)
    (a b : R) (n : ℕ) : (g * a + (1 - g) * b) ^ n = g * a ^ n + (1 - g) * b ^ n := by sorry
