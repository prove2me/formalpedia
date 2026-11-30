-- Prove2me | Theorems.hex_74.hex_d4.Thm_ColomboGeneralK2_OddPlucker_plucker_frame
-- name    : ColomboGeneralK2.OddPlucker.plucker_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:33:59.422995+00:00
-- url     : https://prove2.me/theorems/74d471e6-12a3-4447-8bbc-3fe0ca5e0f63
-- title:
--   Odd Plucker: plucker frame
-- statement:
--   The arbitrary-size, naturally ordered, plus-sign three-term Pluecker
--   identity used by the column-dispersion induction.
--
--   Column `0` is `j₁`, column `1` is the inserted `p`, and column `2` is `jₖ`.
--   Consequently the left side is `den * target`; the two right-side products
--   are the first positive branch and the remaining nonnegative cross branch.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L67-L91
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L67-L91

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.plucker_frame {n : Nat}
    (A : Matrix (Fin 2) (Fin 3) R)
    (B : Matrix (Fin 2) (Fin n) R)
    (C : Matrix (Fin n) (Fin 3) R)
    (D : Matrix (Fin n) (Fin n) R) [Invertible D] :
    (singletonFrame A B C D 1).det * (pairFrame A B C D 0 2).det =
      (singletonFrame A B C D 0).det * (pairFrame A B C D 1 2).det +
        (singletonFrame A B C D 2).det * (pairFrame A B C D 0 1).det := by sorry
