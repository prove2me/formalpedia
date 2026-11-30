-- Prove2me | Theorems.hex_73.hex_04.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyFineMargin_middle_replaceMovable_avoidsOrigin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.middle_replaceMovable_avoidsOrigin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:11.633846+00:00
-- url     : https://prove2.me/theorems/7304f8c4-ff3f-5d13-85ff-c4d26789c654
-- title:
--   Stable Patched Homotopy Fine Margin: middle replace Movable avoids Origin
-- statement:
--   In particular, a boundary-fixed movable replacement within half of the middle-prism margin
--   remains origin-free cellwise.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L271-L293
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyFineMargin.lean#L271-L293

import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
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
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StablePatchedHomotopyBoundary
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open RelativeCollarMiddlePrism
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyFineMargin.middle_replaceMovable_avoidsOrigin
    (hp : Nat.Prime p) (N L : Nat)
    {G₀ G₁ : ZeroFreeMap hp} (K : ZeroFreeHomotopy hp G₀ G₁)
    {margin : Real} (hmargin : 0 < margin)
    (hbase : LocalAffineCoordinateNormMargin hp
      (RelativeCollarMiddlePrism.cellSystem hp N L)
      (middleHomotopyAssignment hp N L K) margin)
    (move : MovableParameter hp (RelativeCollarMiddlePrism.cellSystem hp N L) → Real)
    (hclose : AssignmentClose
      (replaceMovable hp (RelativeCollarMiddlePrism.cellSystem hp N L)
        (middleHomotopyAssignment hp N L K) move)
      (middleHomotopyAssignment hp N L K) (margin / 2)) :
    ∀ q : PrismCell hp N L,
      AvoidsOrigin
        (localVertexMap hp (RelativeCollarMiddlePrism.cellSystem hp N L)
          (replaceMovable hp (RelativeCollarMiddlePrism.cellSystem hp N L)
            (middleHomotopyAssignment hp N L K) move) q) := by sorry
