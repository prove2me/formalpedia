-- Prove2me | Theorems.hex_d8.hex_c3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_retain_localAffineCoordinateNormMargin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.retain_localAffineCoordinateNormMargin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:31.706135+00:00
-- url     : https://prove2.me/theorems/d8c3e405-3dee-5d70-973e-0018b9d4dcb3
-- title:
--   Equivariant Prism Generic Perturbation: retain local Affine Coordinate Norm Margin
-- statement:
--   A perturbation by less than `eps` in every parameter coordinate retains the affine coordinate
--   norm margin, reduced from `m` to `m - eps`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L322-L353
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L322-L353

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.retain_localAffineCoordinateNormMargin
    (hp : Nat.Prime p) (N L : Nat)
    (a' a : Assignment hp N L) {m eps : Real}
    (hmargin : LocalAffineCoordinateNormMargin hp N L a m)
    (hclose : AssignmentClose a' a eps) :
    LocalAffineCoordinateNormMargin hp N L a' (m - eps) := by sorry
