-- Prove2me | Theorems.hex_77.hex_48.Thm_ColomboGeneralK2_factorial_mul_recursivePf_pullback_eq_sum_tuple
-- name    : ColomboGeneralK2.factorial_mul_recursivePf_pullback_eq_sum_tuple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:21:12.05541+00:00
-- url     : https://prove2.me/theorems/7748d560-9afd-4b7d-8ebe-ce576b667fbd
-- title:
--   Colombo General K2: factorial mul recursive Pf pullback eq sum tuple
-- statement:
--   The finite labelled full-domain de Bruijn expansion.  No cancellation of
--   `m!` is used, so the formula remains valid in arbitrary characteristics.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L275-L285
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L275-L285

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.factorial_mul_recursivePf_pullback_eq_sum_tuple
    {R : Type*} [CommRing R] {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R)
    (w : Fin s → R) :
    (m.factorial : R) *
        recursivePf m (pullbackFinset Z w Finset.univ) =
      ∑ x : Fin m → Fin s,
        (∏ q, w (x q)) *
          (selectedPairMatrix Z (List.Vector.ofFn x)).det := by sorry
