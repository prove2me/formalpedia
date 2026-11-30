-- Prove2me | Theorems.hex_a3.hex_b0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismSubdivisionMargin_norm_affineValue_sub_homotopy_le_of_oscillation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.norm_affineValue_sub_homotopy_le_of_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:53.654129+00:00
-- url     : https://prove2.me/theorems/a3b098c3-f46b-55e6-80c6-6e4d42e85487
-- title:
--   Equivariant Prism Subdivision Margin: norm affine Value sub homotopy le of oscillation
-- statement:
--   If the homotopy oscillates by less than `eps` on one refined prism simplex, its affine
--   interpolation from vertex samples differs from the original homotopy by at most `eps`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L186-L242
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L186-L242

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.norm_affineValue_sub_homotopy_le_of_oscillation
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    (q : PrismCell hp N L) (eps : Real)
    (hosc : ∀ u v : StandardSimplex p,
      dist
        (H.map (chart hp N L q (StandardSimplex.toDelta u)))
        (H.map (chart hp N L q (StandardSimplex.toDelta v))) < eps)
    (w : StandardSimplex p) :
    ‖AffinePositiveRayBoundary.VertexMap.affineValue
        (localVertexMap hp N L (homotopyAssignment hp N L H) q) w -
      H.map (chart hp N L q (StandardSimplex.toDelta w))‖ ≤ eps := by sorry
