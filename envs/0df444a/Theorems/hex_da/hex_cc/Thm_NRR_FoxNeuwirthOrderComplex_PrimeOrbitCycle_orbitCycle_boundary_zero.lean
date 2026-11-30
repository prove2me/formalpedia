-- Prove2me | Theorems.hex_da.hex_cc.Thm_NRR_FoxNeuwirthOrderComplex_PrimeOrbitCycle_orbitCycle_boundary_zero
-- name    : NRR.FoxNeuwirthOrderComplex.PrimeOrbitCycle.orbitCycle_boundary_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:24.106176+00:00
-- url     : https://prove2.me/theorems/daccd2ab-d747-580c-bfa6-275a2d1b2927
-- title:
--   Prime Orbit Cycle: orbit Cycle boundary zero
-- statement:
--   The quotient cycle has zero boundary by construction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeOrbitCycle.lean#L195-L199
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeOrbitCycle.lean#L195-L199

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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.PrimeOrbitCycle
open TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.PrimeOrbitCycle.orbitCycle_boundary_zero
    (hp : Nat.Prime p) (f : (orbitCycle hp).Facet) :
    ∑ c : (orbitCycle hp).TopCell,
      (orbitCycle hp).incidence f c * (orbitCycle hp).coefficient c = 0 := by sorry
