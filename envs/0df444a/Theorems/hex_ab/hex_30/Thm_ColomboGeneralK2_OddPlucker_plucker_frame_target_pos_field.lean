-- Prove2me | Theorems.hex_ab.hex_30.Thm_ColomboGeneralK2_OddPlucker_plucker_frame_target_pos_field
-- name    : ColomboGeneralK2.OddPlucker.plucker_frame_target_pos_field
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:27:14.278046+00:00
-- url     : https://prove2.me/theorems/ab3033dd-9c96-5bc1-a3c4-cb77df46bd2e
-- title:
--   Odd Plucker: plucker frame target pos field
-- statement:
--   Ordered-field wrapper for direct use after proving the common-frame
--   minor nonzero.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L136-L150
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L136-L150

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.plucker_frame_target_pos_field {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : Nat}
    (A : Matrix (Fin 2) (Fin 3) K)
    (B : Matrix (Fin 2) (Fin n) K)
    (C : Matrix (Fin n) (Fin 3) K)
    (D : Matrix (Fin n) (Fin n) K) (hD : D.det ≠ 0)
    (hden : 0 < (singletonFrame A B C D 1).det)
    (hsmall : 0 < (singletonFrame A B C D 0).det)
    (hbig : 0 < (pairFrame A B C D 1 2).det)
    (hcrossSmall : 0 ≤ (singletonFrame A B C D 2).det)
    (hcrossBig : 0 ≤ (pairFrame A B C D 0 1).det) :
    0 < (pairFrame A B C D 0 2).det := by sorry
