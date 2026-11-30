-- Prove2me | Theorems.hex_bd.hex_62.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBComplete_exists_smallGenericPerturbation_affinePullback_unconditional
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.exists_smallGenericPerturbation_affinePullback_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:19:47.905989+00:00
-- url     : https://prove2.me/theorems/bd622ec3-5211-532f-b2ad-3c483793ddda
-- title:
--   Stable Full Collar Route BComplete: exists small Generic Perturbation affine Pullback unconditional
-- statement:
--   Steps 2 and 3 specialized to the concrete Step 4 collar: for every positive requested size,
--   there is a small generic perturbation preserving the two horizontal boundary assignments,
--   retaining a positive origin margin, and putting every collar cell in positive-ray general
--   position.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L172-L188
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L172-L188

import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Definitions.hex_61.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBFacetGeometry
import Definitions.hex_78.hex_2b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBComplete
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericPerturbation
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
open StableFullCollarRouteB
open StableFullCollarRouteBGeometry
open StableFullCollarRouteBFacetGeometry
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.exists_smallGenericPerturbation_affinePullback_unconditional
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {eps : Real} (heps : 0 < eps) :
    Nonempty (SmallGenericPerturbationResult hp
      (baseData hp F₀ F₁ H A₀ A₁).collar.cells
      (baseData hp F₀ F₁ H A₀ A₁).assignment eps
      (baseData hp F₀ F₁ H A₀ A₁).margin) := by sorry
