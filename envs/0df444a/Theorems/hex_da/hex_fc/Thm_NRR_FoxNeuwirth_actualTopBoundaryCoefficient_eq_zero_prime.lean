-- Prove2me | Theorems.hex_da.hex_fc.Thm_NRR_FoxNeuwirth_actualTopBoundaryCoefficient_eq_zero_prime
-- name    : NRR.FoxNeuwirth.actualTopBoundaryCoefficient_eq_zero_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:38:48.314105+00:00
-- url     : https://prove2.me/theorems/dafc3632-c750-545b-974a-5f9f4278d8f6
-- title:
--   Fox Neuwirth: actual Top Boundary Coefficient eq zero prime
-- statement:
--   Every actual cellular boundary coefficient vanishes modulo the prime.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FacetShuffleEquiv.lean#L537-L540
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FacetShuffleEquiv.lean#L537-L540

import Definitions.hex_7a.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_ActualCellularBoundary
import Mathlib.Data.Fintype.Sort
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.actualTopBoundaryCoefficient_eq_zero_prime
    (hp : Nat.Prime p) (a : BarredPermutation p) :
    actualTopBoundaryCoefficient a = 0 := by sorry
