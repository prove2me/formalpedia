-- Prove2me | Theorems.hex_77.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:48:25.972136+00:00
-- url     : https://prove2.me/theorems/77f6a9c0-e8cd-50bc-b64f-8b09b7e292b2
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pt pt 244da824244f: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pt pt 244da824244f
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pt pt 244da824244f construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection pt pt 244da824244f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L39-L43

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f {M : Matrix X Y ℤ} {N : Matrix Y X ℤ} (h : M * N = 1) (z : (Σ _ : Unit, X) → ℂ) :
    intCoordPt N (intCoordPt M z) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«pt_pt» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f
