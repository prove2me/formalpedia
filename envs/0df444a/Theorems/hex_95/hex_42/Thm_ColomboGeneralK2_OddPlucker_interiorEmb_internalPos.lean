-- Prove2me | Theorems.hex_95.hex_42.Thm_ColomboGeneralK2_OddPlucker_interiorEmb_internalPos
-- name    : ColomboGeneralK2.OddPlucker.interiorEmb_internalPos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:48.940137+00:00
-- url     : https://prove2.me/theorems/954237b2-c356-42af-8e3d-d7fe56943e1d
-- title:
--   Odd Plucker: interior Emb internal Pos
-- statement:
--   The Odd Plucker construction uses the interior Emb internal Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L515-L520
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L515-L520

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.interiorEmb_internalPos {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p)
    (hpLast : p < Fin.last (n + 2)) :
    interiorEmb n (internalPos p hp0 hpLast) = p := by sorry
