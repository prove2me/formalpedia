-- Prove2me | Theorems.hex_cb.hex_ff.Thm_ColomboGeneralK2_OddPlucker_pairRowFrameIndex_equiv
-- name    : ColomboGeneralK2.OddPlucker.pairRowFrameIndex_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:33:56.169855+00:00
-- url     : https://prove2.me/theorems/cbff34ca-34ea-4e33-8e65-607df9900107
-- title:
--   Odd Plucker: pair Row Frame Index equiv
-- statement:
--   The Odd Plucker construction uses the pair Row Frame Index equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L353-L377
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L353-L377

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.pairRowFrameIndex_equiv (n : Nat) (i : Fin (n + 2)) :
    pairRowFrameIndex n ((pairSumEquiv n).symm i) = qRow n i := by sorry
