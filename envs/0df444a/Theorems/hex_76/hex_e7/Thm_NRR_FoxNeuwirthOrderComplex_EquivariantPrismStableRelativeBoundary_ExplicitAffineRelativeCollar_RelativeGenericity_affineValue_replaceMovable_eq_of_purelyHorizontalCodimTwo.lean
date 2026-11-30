-- Prove2me | Theorems.hex_76.hex_e7.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_affineValue_replaceMovable_eq_of_purelyHorizontalCodimTwo
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.affineValue_replaceMovable_eq_of_purelyHorizontalCodimTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:53:01.523076+00:00
-- url     : https://prove2.me/theorems/76e70a26-5680-5df9-9561-886059025caa
-- title:
--   Relative Genericity: affine Value replace Movable eq of purely Horizontal Codim Two
-- statement:
--   On a purely horizontal codimension-two face, changing movable parameters does not alter the
--   represented affine value.  The two omitted barycentric coordinates vanish, while every retained
--   vertex belongs to a frozen endpoint boundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarGenericity.lean#L297-L324
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarGenericity.lean#L297-L324

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open EquivariantPrismGenericPerturbation
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.affineValue_replaceMovable_eq_of_purelyHorizontalCodimTwo
    (base : Assignment hp C) (move : MovableParameter hp C → Real)
    (q : C.Cell) (w : StandardSimplex p) (i j : Fin (p + 1))
    (hij : i ≠ j) (hzeros : w i = 0 ∧ w j = 0)
    (hpure : IsPurelyHorizontalCodimTwo hp C q (i, omittedIndex i j hij)) :
    affineValue (localVertexMap hp C (replaceMovable hp C base move) q) w =
      affineValue (localVertexMap hp C base q) w := by sorry
