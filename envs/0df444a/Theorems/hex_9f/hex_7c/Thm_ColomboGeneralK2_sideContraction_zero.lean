-- Prove2me | Theorems.hex_9f.hex_7c.Thm_ColomboGeneralK2_sideContraction_zero
-- name    : ColomboGeneralK2.sideContraction_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:56.134423+00:00
-- url     : https://prove2.me/theorems/9f7c33db-41af-592c-b815-b4c89f7e967b
-- title:
--   Colombo General K2: side Contraction zero
-- statement:
--   The Colombo General K2 construction uses the side Contraction zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L204-L213
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L204-L213

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
omit [LinearOrder I]

theorem ColomboGeneralK2.sideContraction_zero {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (h : Fin n) (side : Fin 2) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * Z (pairs.get h) (Fin.succ k) side *
        selectedPairDet (eraseFirstPartnerRows Z k) pairs) = 0 := by sorry
