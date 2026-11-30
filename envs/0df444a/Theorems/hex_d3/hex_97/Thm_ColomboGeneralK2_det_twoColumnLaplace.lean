-- Prove2me | Theorems.hex_d3.hex_97.Thm_ColomboGeneralK2_det_twoColumnLaplace
-- name    : ColomboGeneralK2.det_twoColumnLaplace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:13.341535+00:00
-- url     : https://prove2.me/theorems/d3976ad7-a27f-4c6c-8c9d-2105621ca6ca
-- title:
--   Colombo General K2: det two Column Laplace
-- statement:
--   Laplace expansion through the first two columns, before grouping the two row
--   orders into a `2 x 2` minor.  The nested submatrix removes row `i`, then row
--   `j` from the remaining rows, and removes columns `0`, then `1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L23-L33
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L23-L33

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.det_twoColumnLaplace {n : Nat}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.det =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : Nat) * M i 0 *
        ∑ j : Fin (n + 1), (-1 : R) ^ (j : Nat) * M (i.succAbove j) 1 *
          ((M.submatrix i.succAbove Fin.succ).submatrix j.succAbove Fin.succ).det := by sorry
