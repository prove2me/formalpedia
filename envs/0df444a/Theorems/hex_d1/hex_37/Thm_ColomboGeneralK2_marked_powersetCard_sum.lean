-- Prove2me | Theorems.hex_d1.hex_37.Thm_ColomboGeneralK2_marked_powersetCard_sum
-- name    : ColomboGeneralK2.marked_powersetCard_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:06.88102+00:00
-- url     : https://prove2.me/theorems/d13722ef-b702-48c5-9943-5f1c2339faf2
-- title:
--   Colombo General K2: marked powerset Card sum
-- statement:
--   The Colombo General K2 construction uses the marked powerset Card sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L240-L282
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L240-L282

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.marked_powersetCard_sum {A : Type*} [AddCommMonoid A]
    (U : Finset I) (n : Nat) (F : I → Finset I → A) :
    (∑ chosen ∈ U.powersetCard (n + 1),
      ∑ t ∈ chosen, F t (chosen.erase t)) =
    ∑ t ∈ U, ∑ rest ∈ (U.erase t).powersetCard n, F t rest := by sorry
