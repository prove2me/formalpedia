-- Prove2me | Theorems.hex_58.hex_6f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBComplete_smallGenericPerturbation_affinePullback_exists
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.smallGenericPerturbation_affinePullback_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:20:06.917698+00:00
-- url     : https://prove2.me/theorems/586f6711-9faf-58bb-bdef-80150b5e32e0
-- title:
--   Stable Full Collar Route BComplete: small Generic Perturbation affine Pullback exists
-- statement:
--   An explicit witness form of the unconditional Route B output.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L191-L217
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean#L191-L217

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBComplete.smallGenericPerturbation_affinePullback_exists
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {eps : Real} (heps : 0 < eps) :
    ∃ R : SmallGenericPerturbationResult hp
        (baseData hp F₀ F₁ H A₀ A₁).collar.cells
        (baseData hp F₀ F₁ H A₀ A₁).assignment eps
        (baseData hp F₀ F₁ H A₀ A₁).margin,
      (∀ {s : Parameter hp (baseData hp F₀ F₁ H A₀ A₁).collar.cells},
        IsFrozenParameter hp (baseData hp F₀ F₁ H A₀ A₁).collar.cells s →
        assignmentOfMovableParameters hp
            (baseData hp F₀ F₁ H A₀ A₁).collar.cells
            (baseData hp F₀ F₁ H A₀ A₁).assignment R.move s =
          (baseData hp F₀ F₁ H A₀ A₁).assignment s) ∧
      (∀ q : (baseData hp F₀ F₁ H A₀ A₁).collar.cells.Cell,
        PositiveRayGeneralPosition hp
          (localVertexMap hp
            (baseData hp F₀ F₁ H A₀ A₁).collar.cells
            (assignmentOfMovableParameters hp
              (baseData hp F₀ F₁ H A₀ A₁).collar.cells
              (baseData hp F₀ F₁ H A₀ A₁).assignment R.move) q)) := by sorry
