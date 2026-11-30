-- Prove2me | Theorems.hex_b6.hex_47.Thm_NRR_BarredPermutation_primeSymmetry_action_free
-- name    : NRR.BarredPermutation.primeSymmetry_action_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:24.236507+00:00
-- url     : https://prove2.me/theorems/b6470c3f-eb91-565f-a419-174ed86a1e40
-- title:
--   Barred Permutation: prime Symmetry action free
-- statement:
--   Relabelling of a barred permutation is free because its rank is a permutation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeOrbitCycle.lean#L37-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeOrbitCycle.lean#L37-L54

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
import Definitions.hex_3d.hex_a8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient
import Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.primeSymmetry_action_free
    (hp : Nat.Prime p) {g : PrimeSymmetry hp} {c : BarredPermutation p}
    (hgc : g • c = c) : g = 1 := by sorry
