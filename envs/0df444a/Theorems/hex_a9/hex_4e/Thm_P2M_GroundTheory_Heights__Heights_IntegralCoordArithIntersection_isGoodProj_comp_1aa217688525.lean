-- Prove2me | Theorems.hex_a9.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp_1aa217688525
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp_1aa217688525
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:58:12.47517+00:00
-- url     : https://prove2.me/theorems/a94efe80-8b33-5f66-bef5-51bd393d0181
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp 1aa217688525: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp 1aa2176885
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp 1aa217688525 construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection is Good Proj comp 1aa217688525 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L95-L102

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp_1aa217688525 (hAB : A * B = 1) (hBA : B * A = 1) {Q : Ideal (MRing (dualBlocks X))}
    {Ψ₂ : (((k : Unit) → dualBlocks Y k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (h : IsGoodProj (Q.comap (intCoordSubst A)) Ψ₂) : IsGoodProj Q (Ψ₂ ∘ₗ segreMap A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«isGoodProj_comp» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp_1aa217688525
