-- Prove2me | Theorems.hex_cd.hex_85.Thm_ColomboGeneralK2_ambient_mul_antiDiagonal_mul_transpose
-- name    : ColomboGeneralK2.ambient_mul_antiDiagonal_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:19.959738+00:00
-- url     : https://prove2.me/theorems/cd852cf7-56b0-5d56-9d87-bc1a3fe81285
-- title:
--   Colombo General K2: ambient mul anti Diagonal mul transpose
-- statement:
--   Matrix-level form of the literal pullback identity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L87-L92
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L87-L92

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.ambient_mul_antiDiagonal_mul_transpose {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (w : I → R) (U : Finset I) :
    (ambientPairMatrix Z U * antiDiagonalBlockMatrix w U) *
        (ambientPairMatrix Z U).transpose = pullbackFinset Z w U := by sorry
