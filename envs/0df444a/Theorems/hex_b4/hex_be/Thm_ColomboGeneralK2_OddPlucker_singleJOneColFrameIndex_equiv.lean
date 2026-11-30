-- Prove2me | Theorems.hex_b4.hex_be.Thm_ColomboGeneralK2_OddPlucker_singleJOneColFrameIndex_equiv
-- name    : ColomboGeneralK2.OddPlucker.singleJOneColFrameIndex_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:54.558924+00:00
-- url     : https://prove2.me/theorems/b4be9f2e-a5b9-5fe2-a54a-04ebdf4b5420
-- title:
--   Odd Plucker: single JOne Col Frame Index equiv
-- statement:
--   The Odd Plucker construction uses the single JOne Col Frame Index equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L571-L610
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L571-L610

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.singleJOneColFrameIndex_equiv {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 1)) :
    singleJOneColFrameIndex p ((singleSumEquiv n).symm i) =
      smallJOneEmb p hpLast i := by sorry
