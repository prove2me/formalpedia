-- Prove2me | Theorems.hex_4d.hex_a3.Thm_ColomboGeneralK2_OddPlucker_det_perm_perm
-- name    : ColomboGeneralK2.OddPlucker.det_perm_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:38:09.678216+00:00
-- url     : https://prove2.me/theorems/4da31c21-3c08-535c-849b-ee2d250a047f
-- title:
--   Odd Plucker: det perm perm
-- statement:
--   The Odd Plucker construction uses the det perm perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L646-L654
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L646-L654

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.det_perm_perm {m : Nat} (M : Matrix (Fin m) (Fin m) R)
    (r c : Equiv.Perm (Fin m)) :
    (M.submatrix r c).det = (r.sign : R) * (c.sign : R) * M.det := by sorry
