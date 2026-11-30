-- Prove2me | Theorems.hex_5c.hex_e6.Thm_NRR_FoxNeuwirthOrderComplex_SubdivisionPrismAffine_linearMap_apply_eq_sum_vertices
-- name    : NRR.FoxNeuwirthOrderComplex.SubdivisionPrismAffine.linearMap_apply_eq_sum_vertices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:32.457177+00:00
-- url     : https://prove2.me/theorems/5ce6a986-819c-58a8-ade7-2e3cecdc21ec
-- title:
--   Subdivision Prism Affine: linear Map apply eq sum vertices
-- statement:
--   A linear map on barycentric coordinate vectors is determined by its values on the standard
--   vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionPrismAffine.lean#L113-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionPrismAffine.lean#L113-L125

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

theorem NRR.FoxNeuwirthOrderComplex.SubdivisionPrismAffine.linearMap_apply_eq_sum_vertices
    {n : Nat} {E : Type} [AddCommMonoid E] [Module Real E]
    (f : (Fin (n + 1) → Real) →ₗ[Real] E) (w : Delta n) :
    f w.1 = ∑ i : Fin (n + 1), w i • f (stdVerts n i) := by sorry
