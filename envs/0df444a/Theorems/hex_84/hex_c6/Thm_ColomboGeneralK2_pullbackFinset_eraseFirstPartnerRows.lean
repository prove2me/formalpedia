-- Prove2me | Theorems.hex_84.hex_c6.Thm_ColomboGeneralK2_pullbackFinset_eraseFirstPartnerRows
-- name    : ColomboGeneralK2.pullbackFinset_eraseFirstPartnerRows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:15.128966+00:00
-- url     : https://prove2.me/theorems/84c63f21-9c7d-5461-89a2-91197b2d2a85
-- title:
--   Colombo General K2: pullback Finset erase First Partner Rows
-- statement:
--   The Colombo General K2 construction uses the pullback Finset erase First Partner Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L457-L464
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L457-L464

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
omit [LinearOrder I]

theorem ColomboGeneralK2.pullbackFinset_eraseFirstPartnerRows {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (w : I → R) (U : Finset I) (k : Fin (2 * n + 1)) :
    pullbackFinset (eraseFirstPartnerRows Z k) w U =
      (pullbackFinset Z w U).submatrix
        (fun i ↦ Fin.succ (k.succAbove i))
        (fun j ↦ Fin.succ (k.succAbove j)) := by sorry
