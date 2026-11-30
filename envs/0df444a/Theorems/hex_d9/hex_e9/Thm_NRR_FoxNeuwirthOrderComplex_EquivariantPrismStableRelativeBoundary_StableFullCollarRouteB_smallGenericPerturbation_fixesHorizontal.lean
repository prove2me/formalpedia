-- Prove2me | Theorems.hex_d9.hex_e9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteB_smallGenericPerturbation_fixesHorizontal
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB.smallGenericPerturbation_fixesHorizontal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:06:30.878545+00:00
-- url     : https://prove2.me/theorems/d9e97552-f16e-5bf4-990a-ac0a6aacf9a6
-- title:
--   Stable Full Collar Route B: small Generic Perturbation fixes Horizontal
-- statement:
--   The selected perturbation fixes the two horizontal endpoint assignments literally.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteB.lean#L83-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteB.lean#L83-L103

import Definitions.hex_94.hex_6b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMarginAffinePullback
import Definitions.hex_e1.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBStepsOneToSix
import Definitions.hex_39.hex_94.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteB
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteB.smallGenericPerturbation_fixesHorizontal
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    (G : GeometricInput hp F₀ F₁ H A₀ A₁)
    {eps : Real} (heps : 0 < eps) :
    ∃ R : SmallGenericPerturbationResult hp
        (baseData hp F₀ F₁ H A₀ A₁).collar.cells
        (baseData hp F₀ F₁ H A₀ A₁).assignment eps
        (baseData hp F₀ F₁ H A₀ A₁).margin,
      ∀ {s : Parameter hp (baseData hp F₀ F₁ H A₀ A₁).collar.cells},
        IsFrozenParameter hp (baseData hp F₀ F₁ H A₀ A₁).collar.cells s →
        assignmentOfMovableParameters hp
            (baseData hp F₀ F₁ H A₀ A₁).collar.cells
            (baseData hp F₀ F₁ H A₀ A₁).assignment R.move s =
          (baseData hp F₀ F₁ H A₀ A₁).assignment s := by sorry
