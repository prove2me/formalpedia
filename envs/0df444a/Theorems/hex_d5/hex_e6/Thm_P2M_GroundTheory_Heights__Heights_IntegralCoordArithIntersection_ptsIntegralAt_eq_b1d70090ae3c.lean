-- Prove2me | Theorems.hex_d5.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_ptsIntegralAt_eq_b1d70090ae3c
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_ptsIntegralAt_eq_b1d70090ae3c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:58:20.441783+00:00
-- url     : https://prove2.me/theorems/d5e60e05-65b8-5ea4-b48c-33a02ec6e871
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pts Integral At eq b1d70090ae3c: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pts Integral At eq b1d70090
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pts Integral At eq b1d70090ae3c construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pts Integral At eq b1d70090ae3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L157-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L157-L183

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_ptsIntegralAt_eq_b1d70090ae3c (hSheet : SheetIndepStatement) (hAB : A * B = 1) (hBA : B * A = 1)
    (Q : Ideal (MRing (dualBlocks X))) (L : Fin e → ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks X)) (Ab : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks X))
    (s : MRing (dualBlocks X)) (hQ : IsArithVar Q (e + 1)) (hL : ∀ j, IsSmoothHerm (L j))
    (hAb : IsSmoothHerm Ab) (hs : IsSectionOn Q Ab s)
    (Ψ₂ : (((k : Unit) → dualBlocks Y k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hΨ₂ : IsGoodProj (Q.comap (intCoordSubst A)) Ψ₂) :
    ptsIntegralAt (Q.comap (intCoordSubst A)) Ψ₂
        (fun j z => Real.log ((intCoordLine B ⟨A, hBA⟩ (L j)).h z))
        (logNorm (intCoordLine B ⟨A, hBA⟩ Ab) (intCoordSubst B s)) =
      ptsIntegralAt Q (Ψ₂ ∘ₗ segreMap A) (fun j z => Real.log ((L j).h z)) (logNorm Ab s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«ptsIntegralAt_eq» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_ptsIntegralAt_eq_b1d70090ae3c
