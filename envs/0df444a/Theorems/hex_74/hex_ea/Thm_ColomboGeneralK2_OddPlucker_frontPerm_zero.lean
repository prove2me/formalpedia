-- Prove2me | Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
-- name    : ColomboGeneralK2.OddPlucker.frontPerm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:33:31.214669+00:00
-- url     : https://prove2.me/theorems/74eae8a6-a6e1-5f86-a629-85b86f07ab4e
-- title:
--   Odd Plucker: front Perm zero
-- statement:
--   The Odd Plucker construction uses the front Perm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L212-L215
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L212-L215

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.frontPerm_zero {m : Nat} (p : Fin (m + 1)) : frontPerm p 0 = p := by sorry
