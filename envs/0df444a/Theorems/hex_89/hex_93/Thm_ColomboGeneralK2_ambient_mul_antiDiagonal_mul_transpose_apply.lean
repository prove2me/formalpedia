-- Prove2me | Theorems.hex_89.hex_93.Thm_ColomboGeneralK2_ambient_mul_antiDiagonal_mul_transpose_apply
-- name    : ColomboGeneralK2.ambient_mul_antiDiagonal_mul_transpose_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:50.717819+00:00
-- url     : https://prove2.me/theorems/899302a4-9c61-5cf0-8b11-e4ad2570962c
-- title:
--   Colombo General K2: ambient mul anti Diagonal mul transpose apply
-- statement:
--   The literal chained matrix product is exactly the entrywise finite pullback
--   used by the general AD-MS theorem.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L68-L84
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L68-L84

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.ambient_mul_antiDiagonal_mul_transpose_apply {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (w : I → R) (U : Finset I)
    (i j : Fin (2 * m)) :
    ((ambientPairMatrix Z U * antiDiagonalBlockMatrix w U) *
        (ambientPairMatrix Z U).transpose) i j =
      pullbackFinset Z w U i j := by sorry
