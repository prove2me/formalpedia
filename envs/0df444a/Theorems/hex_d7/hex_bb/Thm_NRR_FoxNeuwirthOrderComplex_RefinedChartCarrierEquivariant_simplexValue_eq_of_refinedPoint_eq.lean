-- Prove2me | Theorems.hex_d7.hex_bb.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_simplexValue_eq_of_refinedPoint_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.simplexValue_eq_of_refinedPoint_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:05.066868+00:00
-- url     : https://prove2.me/theorems/d7bb7def-da66-54f4-a4e1-1acbcdd5b17a
-- title:
--   Refined Chart Carrier Equivariant: simplex Value eq of refined Point eq
-- statement:
--   Affine interpolation of globally sampled values agrees on arbitrary overlapping refined
--   maximal charts.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L186-L221
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L186-L221

import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open RefinedChartCarrierCore
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.simplexValue_eq_of_refinedPoint_eq
    (hp : Nat.Prime p) (N : Nat)
    (s t : Simplex p (p - 1))
    (rho sigma : RefinementWord p N)
    (F : ContinuousCoordinateMap p)
    (w v : StandardSimplex (p - 1))
    (h : s.refinedPoint N rho w = t.refinedPoint N sigma v) :
    simplexValue s N rho F w = simplexValue t N sigma F v := by sorry
