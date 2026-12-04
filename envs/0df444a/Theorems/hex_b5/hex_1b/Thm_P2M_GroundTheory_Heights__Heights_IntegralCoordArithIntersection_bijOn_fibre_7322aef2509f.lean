-- Prove2me | Theorems.hex_b5.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_bijOn_fibre_7322aef2509f
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_bijOn_fibre_7322aef2509f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:59:26.190761+00:00
-- url     : https://prove2.me/theorems/b51ba4a7-47f8-5dcf-b57f-a0825e4421b2
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection bij On fibre 7322aef2509f: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection bij On fibre 7322aef2509f
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection bij On fibre 7322aef2509f construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection bij On fibre 7322aef2509f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L111-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L111-L127

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {e : ℕ}
variable {A : Matrix X Y ℤ} {B : Matrix Y X ℤ}

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_bijOn_fibre_7322aef2509f (hAB : A * B = 1) (hBA : B * A = 1) (Q : Ideal (MRing (dualBlocks X)))
    (Ψ₂ : (((k : Unit) → dualBlocks Y k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (y : Fin e → ℂ) :
    Set.BijOn (segreMap B) (ReciprocityTheory.ChartRestriction.G.Geo.fibre (Q.comap (intCoordSubst A)) Ψ₂ y) (ReciprocityTheory.ChartRestriction.G.Geo.fibre Q (Ψ₂ ∘ₗ segreMap A) y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«bijOn_fibre» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_bijOn_fibre_7322aef2509f
