-- Prove2me | Theorems.hex_bd.hex_54.Thm_ColomboGeneralK2_sort_erase
-- name    : ColomboGeneralK2.sort_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:49.046811+00:00
-- url     : https://prove2.me/theorems/bd546115-7d26-48a3-9f5c-0014cd514ccb
-- title:
--   Colombo General K2: sort erase
-- statement:
--   The Colombo General K2 construction uses the sort erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L56-L63
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L56-L63

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.sort_erase {I : Type*} [LinearOrder I] (S : Finset I) (t : I) :
    (S.erase t).sort = (S.sort).erase t := by sorry
