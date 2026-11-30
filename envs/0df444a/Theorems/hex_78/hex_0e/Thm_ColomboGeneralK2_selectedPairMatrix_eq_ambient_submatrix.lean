-- Prove2me | Theorems.hex_78.hex_0e.Thm_ColomboGeneralK2_selectedPairMatrix_eq_ambient_submatrix
-- name    : ColomboGeneralK2.selectedPairMatrix_eq_ambient_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:06.956899+00:00
-- url     : https://prove2.me/theorems/780e4c22-04e8-46a9-9b38-0c723f3d4133
-- title:
--   Colombo General K2: selected Pair Matrix eq ambient submatrix
-- statement:
--   The canonically sorted selected matrix is the literal finite ambient matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L115-L121
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean#L115-L121

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [LinearOrder I]

theorem ColomboGeneralK2.selectedPairMatrix_eq_ambient_submatrix {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (S : Finset I) (hs : S.card = m) :
    selectedPairMatrix Z (sortedPairVectorOfCard S hs) =
      (ambientPairMatrix Z S).submatrix id (selectedPairColumnEquiv S hs) := by sorry
