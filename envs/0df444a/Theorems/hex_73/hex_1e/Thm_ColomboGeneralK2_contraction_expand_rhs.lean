-- Prove2me | Theorems.hex_73.hex_1e.Thm_ColomboGeneralK2_contraction_expand_rhs
-- name    : ColomboGeneralK2.contraction_expand_rhs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:42.94878+00:00
-- url     : https://prove2.me/theorems/731ef4dc-4bed-5a53-b59a-c4bd069b7a31
-- title:
--   Colombo General K2: contraction expand rhs
-- statement:
--   The Colombo General K2 construction uses the contraction expand rhs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L373-L391
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L373-L391

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.contraction_expand_rhs {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R) (w : I → R)
    (V : Finset I) (t : I) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
        finsetADMSRhs n (eraseFirstPartnerRows Z k) w V) =
    ∑ S ∈ V.powersetCard n,
      (∏ r ∈ S, w r) *
        (∑ k : Fin (2 * n + 1),
          (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
            selectedPairDetFinset (eraseFirstPartnerRows Z k) S) := by sorry
