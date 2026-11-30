-- Prove2me | Theorems.hex_71.hex_36.Thm_NRR_FoxNeuwirth_prime_dvd_unsignedFacetCoefficient
-- name    : NRR.FoxNeuwirth.prime_dvd_unsignedFacetCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:16:30.634948+00:00
-- url     : https://prove2.me/theorems/7136de19-eb7c-5d6b-92d0-f669699f3b97
-- title:
--   Fox Neuwirth: prime dvd unsigned Facet Coefficient
-- statement:
--   The Fox Neuwirth construction uses the prime dvd unsigned Facet Coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L74-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L74-L77

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
variable {p k : ℕ}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.prime_dvd_unsignedFacetCoefficient
    (hp : Nat.Prime p) (hk0 : 0 < k) (hkp : k < p) :
    (p : ℤ) ∣ unsignedFacetCoefficient p k := by sorry
