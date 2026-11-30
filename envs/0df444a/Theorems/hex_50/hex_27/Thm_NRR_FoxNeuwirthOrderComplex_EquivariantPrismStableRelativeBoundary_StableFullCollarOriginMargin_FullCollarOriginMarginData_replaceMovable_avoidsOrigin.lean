-- Prove2me | Theorems.hex_50.hex_27.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarOriginMargin_FullCollarOriginMarginData_replaceMovable_avoidsOrigin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData.replaceMovable_avoidsOrigin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:28.465204+00:00
-- url     : https://prove2.me/theorems/50277646-4609-551b-8842-489294e122c1
-- title:
--   Full Collar Origin Margin Data: replace Movable avoids Origin
-- statement:
--   In particular, a boundary-fixed movable replacement within half of the global margin remains
--   origin-free.  Exact endpoint values are retained by the definition of `replaceMovable`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMargin.lean#L132-L148
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMargin.lean#L132-L148

import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
import Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open StablePatchedHomotopyFineMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData.replaceMovable_avoidsOrigin
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (D : FullCollarOriginMarginData hp H A₀ A₁)
    (move : MovableParameter hp D.collar.cells → Real)
    (hclose : AssignmentClose
      (replaceMovable hp D.collar.cells D.assignment move)
      D.assignment (D.margin / 2)) :
    ∀ q : D.collar.cells.Cell,
      AvoidsOrigin
        (localVertexMap hp D.collar.cells
          (replaceMovable hp D.collar.cells D.assignment move) q) := by sorry
