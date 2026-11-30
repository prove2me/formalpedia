-- Prove2me | Theorems.hex_6f.hex_3a.Thm_ColomboGeneralK2_OddPlucker_pairJOnePColFrameIndex_equiv
-- name    : ColomboGeneralK2.OddPlucker.pairJOnePColFrameIndex_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:42.700911+00:00
-- url     : https://prove2.me/theorems/6f3a27f5-8ac2-5300-8a27-a6981e8ff0fe
-- title:
--   Odd Plucker: pair JOne PCol Frame Index equiv
-- statement:
--   The Odd Plucker construction uses the pair JOne PCol Frame Index equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L447-L486
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L447-L486

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.pairJOnePColFrameIndex_equiv {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 2)) :
    pairJOnePColFrameIndex p ((pairSumEquiv n).symm i) =
      prefixEmb n (qBigJOneP p hpLast i) := by sorry
