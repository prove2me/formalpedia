-- Prove2me | Theorems.hex_67.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_logNorm_pt_e241d151629a
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_logNorm_pt_e241d151629a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:58:24.643025+00:00
-- url     : https://prove2.me/theorems/679dd173-a761-5333-b76b-0321728d67dc
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection log Norm pt e241d151629a: P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection log Norm pt e241d151629a
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection log Norm pt e241d151629a construction uses the P2 M Ground Theory Heights  Heights Integral Coord Arith Intersection log Norm pt e241d151629a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L151-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordArInt.lean#L151-L155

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_logNorm_pt_e241d151629a (hBA : B * A = 1) (Ab : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks X)) (s : MRing (dualBlocks X))
    (z₂ : (Σ _ : Unit, Y) → ℂ) :
    logNorm (intCoordLine B ⟨A, hBA⟩ Ab) (intCoordSubst B s) z₂ = logNorm Ab s (intCoordPt B z₂) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordArithIntersection».«logNorm_pt» := P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_logNorm_pt_e241d151629a
