-- Prove2me | Theorems.hex_d2.hex_d4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismSubdivisionMargin_exists_generic_perturbation_after_staircase_refinement
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_generic_perturbation_after_staircase_refinement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:06.085877+00:00
-- url     : https://prove2.me/theorems/d2d43294-32aa-533c-a48c-fb87aabf20ee
-- title:
--   Equivariant Prism Subdivision Margin: exists generic perturbation after staircase refinement
-- statement:
--   After any preselected spatial subdivision, one can choose a staircase refinement and obtain a
--   compatible equivariant generic perturbation satisfying full local general position and retaining a
--   positive zero-free margin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L284-L292
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L284-L292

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_generic_perturbation_after_staircase_refinement
    (hp : Nat.Prime p) (N : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁) :
    ∃ (L : Nat) (m : Real), 0 < m ∧
      Nonempty (Result hp N L H m) := by sorry
