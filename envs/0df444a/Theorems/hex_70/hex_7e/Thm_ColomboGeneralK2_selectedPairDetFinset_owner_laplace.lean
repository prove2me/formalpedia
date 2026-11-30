-- Prove2me | Theorems.hex_70.hex_7e.Thm_ColomboGeneralK2_selectedPairDetFinset_owner_laplace
-- name    : ColomboGeneralK2.selectedPairDetFinset_owner_laplace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:49.242443+00:00
-- url     : https://prove2.me/theorems/707e9efd-0e56-5df8-9282-d05cfdfd9c94
-- title:
--   Colombo General K2: selected Pair Det Finset owner laplace
-- statement:
--   The Colombo General K2 construction uses the selected Pair Det Finset owner laplace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L139-L173
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L139-L173

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.selectedPairDetFinset_owner_laplace {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (S : Finset I) (hs : S.card = n + 1) :
    selectedPairDetFinset Z S =
      ∑ t ∈ S, ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
          selectedPairDetFinset (eraseFirstPartnerRows Z k) (S.erase t) := by sorry
