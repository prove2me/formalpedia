-- Prove2me | Theorems.hex_bb.hex_dd.Thm_ColomboGeneralK2_recursivePf_pullbackFinset
-- name    : ColomboGeneralK2.recursivePf_pullbackFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:19.1992+00:00
-- url     : https://prove2.me/theorems/bbdd2b7b-2660-50f1-9aeb-b8fbf066e602
-- title:
--   Colombo General K2: recursive Pf pullback Finset
-- statement:
--   The Colombo General K2 construction uses the recursive Pf pullback Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L472-L485
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L472-L485

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.recursivePf_pullbackFinset (m : Nat)
    (Z : I → Fin (2 * m) → Fin 2 → R) (w : I → R) (U : Finset I) :
    recursivePf m (pullbackFinset Z w U) = finsetADMSRhs m Z w U := by sorry
