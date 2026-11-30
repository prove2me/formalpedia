-- Prove2me | Theorems.hex_4d.hex_e9.Thm_ColomboGeneralK2_sum_tupleTerm_eq_factorial_mul_subset_sum
-- name    : ColomboGeneralK2.sum_tupleTerm_eq_factorial_mul_subset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:11.201966+00:00
-- url     : https://prove2.me/theorems/4de90bad-c184-59ab-a62b-f582525777f7
-- title:
--   Colombo General K2: sum tuple Term eq factorial mul subset sum
-- statement:
--   The Colombo General K2 construction uses the sum tuple Term eq factorial mul subset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L221-L269
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L221-L269

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.sum_tupleTerm_eq_factorial_mul_subset_sum {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (w : Fin s → R) :
    (∑ x : Fin m → Fin s, tupleTerm Z w x) =
      (m.factorial : R) *
        ∑ S ∈ (Finset.univ : Finset (Fin s)).powersetCard m,
          (∏ t ∈ S, w t) * selectedPairDetFinset Z S := by sorry
