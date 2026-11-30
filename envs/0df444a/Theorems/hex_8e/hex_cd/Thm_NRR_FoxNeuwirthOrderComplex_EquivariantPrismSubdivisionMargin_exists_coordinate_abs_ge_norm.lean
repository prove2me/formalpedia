-- Prove2me | Theorems.hex_8e.hex_cd.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismSubdivisionMargin_exists_coordinate_abs_ge_norm
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_coordinate_abs_ge_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:01.201795+00:00
-- url     : https://prove2.me/theorems/8ecd2982-bb04-5583-9caa-e128f4f2e263
-- title:
--   Equivariant Prism Subdivision Margin: exists coordinate abs ge norm
-- statement:
--   In a nonempty finite product, some coordinate has absolute value at least the product norm.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L106-L118
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L106-L118

import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_coordinate_abs_ge_norm
    (hp : Nat.Prime p) (x : Fin p → Real) :
    ∃ j : Fin p, ‖x‖ ≤ |x j| := by sorry
