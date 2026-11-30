-- Prove2me | Theorems.hex_9b.hex_29.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_simplex_active_vertex_and_coefficient_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.simplex_active_vertex_and_coefficient_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:04.620458+00:00
-- url     : https://prove2.me/theorems/9b290a79-6144-59d0-8ce4-41ce0da61541
-- title:
--   Refined Chart Carrier Equivariant: simplex active vertex and coefficient eq
-- statement:
--   Active refined vertices and their source coefficients are independent of the maximal chart.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L101-L182
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L101-L182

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.simplex_active_vertex_and_coefficient_eq
    (hp : Nat.Prime p) (N : Nat)
    (s t : Simplex p (p - 1))
    (rho sigma : RefinementWord p N)
    (x y : Delta (p - 1))
    (h : s.refinedPoint N rho (StandardSimplex.ofDelta x) =
      t.refinedPoint N sigma (StandardSimplex.ofDelta y))
    (i : Fin p) (hi : 0 < x (maximalCoordinateIndex i)) :
    s.refinedVertex N rho i = t.refinedVertex N sigma i ∧ y (maximalCoordinateIndex i) = x (maximalCoordinateIndex i) := by sorry
