-- Prove2me | Theorems.hex_48.hex_c2.Thm_ColomboGeneralK2_weighted_contraction_powerset_erase
-- name    : ColomboGeneralK2.weighted_contraction_powerset_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:05.713539+00:00
-- url     : https://prove2.me/theorems/48c217ee-acd1-5695-a92e-590377a70fb0
-- title:
--   Colombo General K2: weighted contraction powerset erase
-- statement:
--   The Colombo General K2 construction uses the weighted contraction powerset erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L341-L371
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L341-L371

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.weighted_contraction_powerset_erase {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R) (w : I → R)
    (U : Finset I) {t : I} (_htU : t ∈ U) :
    (∑ S ∈ (U.erase t).powersetCard n,
      (∏ r ∈ S, w r) *
        (∑ k : Fin (2 * n + 1),
          (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
            selectedPairDetFinset (eraseFirstPartnerRows Z k) S)) =
    ∑ S ∈ U.powersetCard n,
      (∏ r ∈ S, w r) *
        (∑ k : Fin (2 * n + 1),
          (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
            selectedPairDetFinset (eraseFirstPartnerRows Z k) S) := by sorry
