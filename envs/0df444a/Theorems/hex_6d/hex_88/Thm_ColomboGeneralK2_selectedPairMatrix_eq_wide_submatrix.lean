-- Prove2me | Theorems.hex_6d.hex_88.Thm_ColomboGeneralK2_selectedPairMatrix_eq_wide_submatrix
-- name    : ColomboGeneralK2.selectedPairMatrix_eq_wide_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:39.372463+00:00
-- url     : https://prove2.me/theorems/6d88ec2d-b696-5dd2-92e7-7e2c89732ae0
-- title:
--   Colombo General K2: selected Pair Matrix eq wide submatrix
-- statement:
--   `selectedPairMatrix` really is a square submatrix of the wide matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L35-L39
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L35-L39

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*}

theorem ColomboGeneralK2.selectedPairMatrix_eq_wide_submatrix {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    selectedPairMatrix Z pairs =
      (widePairMatrix Z).submatrix id (selectedPairColumn pairs) := by sorry
