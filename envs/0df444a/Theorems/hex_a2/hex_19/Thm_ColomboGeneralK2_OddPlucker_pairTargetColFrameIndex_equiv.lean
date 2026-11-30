-- Prove2me | Theorems.hex_a2.hex_19.Thm_ColomboGeneralK2_OddPlucker_pairTargetColFrameIndex_equiv
-- name    : ColomboGeneralK2.OddPlucker.pairTargetColFrameIndex_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:26.223887+00:00
-- url     : https://prove2.me/theorems/a219d27a-c0de-55c2-838a-524a12fd01d4
-- title:
--   Odd Plucker: pair Target Col Frame Index equiv
-- statement:
--   The Odd Plucker construction uses the pair Target Col Frame Index equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L379-L399
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L379-L399

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.pairTargetColFrameIndex_equiv {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 2)) :
    pairTargetColFrameIndex p ((pairSumEquiv n).symm i) =
      p.succAboveOrderEmb (qRow n i) := by sorry
