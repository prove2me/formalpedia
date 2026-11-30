-- Prove2me | Theorems.hex_c5.hex_71.Thm_ColomboGeneralK2_OddPlucker_interiorEmb_succAbove_internal
-- name    : ColomboGeneralK2.OddPlucker.interiorEmb_succAbove_internal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:49.289729+00:00
-- url     : https://prove2.me/theorems/c571ba57-1ca8-423a-8eac-199ae9648003
-- title:
--   Odd Plucker: interior Emb succ Above internal
-- statement:
--   The Odd Plucker construction uses the interior Emb succ Above internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L522-L543
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L522-L543

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.interiorEmb_succAbove_internal {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p)
    (hpLast : p < Fin.last (n + 2)) (i : Fin n) :
    interiorEmb n ((internalPos p hp0 hpLast).succAbove i) = commonColEmb p i := by sorry
