-- Prove2me | Theorems.hex_7a.hex_3a.Thm_ColomboGeneralK2_pairContraction_mem_zero
-- name    : ColomboGeneralK2.pairContraction_mem_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:56.689128+00:00
-- url     : https://prove2.me/theorems/7a3ade8d-b6c5-530b-acb3-286147959b79
-- title:
--   Colombo General K2: pair Contraction mem zero
-- statement:
--   The Colombo General K2 construction uses the pair Contraction mem zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L216-L238
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L216-L238

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
omit [LinearOrder I]

theorem ColomboGeneralK2.pairContraction_mem_zero {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (h : Fin n) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z (pairs.get h) 0 (Fin.succ k) *
        selectedPairDet (eraseFirstPartnerRows Z k) pairs) = 0 := by sorry
