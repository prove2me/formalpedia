-- Prove2me | Theorems.hex_c8.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_SubdivisionPrismAffine_chart_spatial_affine
-- name    : NRR.FoxNeuwirthOrderComplex.SubdivisionPrismAffine.chart_spatial_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:16.508133+00:00
-- url     : https://prove2.me/theorems/c83b1876-dfe7-5691-aa7d-aad82fe035c5
-- title:
--   Subdivision Prism Affine: chart spatial affine
-- statement:
--   Every spatial coordinate of the refined prism chart is the barycentric interpolation of its
--   vertex coordinates.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionPrismAffine.lean#L190-L205
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionPrismAffine.lean#L190-L205

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_ba.hex_27.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismAffine
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.SubdivisionPrismAffine
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.SubdivisionPrismAffine.chart_spatial_affine
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L)
    (w : Delta p) (c : BarredPermutation p) :
    (SubdivisionPrismCharts.chart hp N L q w).1 c =
      ∑ i : Fin (p + 1), w i * (SubdivisionPrismCharts.vertex hp N L q i).1 c := by sorry
