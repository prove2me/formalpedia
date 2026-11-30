-- Prove2me | Theorems.hex_d0.hex_2d.Thm_ColomboGeneralK2_rhs_contraction_erase
-- name    : ColomboGeneralK2.rhs_contraction_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:13.533527+00:00
-- url     : https://prove2.me/theorems/d02d9224-00c1-5f77-9630-26f059735aec
-- title:
--   Colombo General K2: rhs contraction erase
-- statement:
--   The Colombo General K2 construction uses the rhs contraction erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L393-L403
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L393-L403

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.rhs_contraction_erase {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R) (w : I → R)
    (U : Finset I) {t : I} (htU : t ∈ U) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
        finsetADMSRhs n (eraseFirstPartnerRows Z k) w (U.erase t)) =
    ∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
        finsetADMSRhs n (eraseFirstPartnerRows Z k) w U := by sorry
