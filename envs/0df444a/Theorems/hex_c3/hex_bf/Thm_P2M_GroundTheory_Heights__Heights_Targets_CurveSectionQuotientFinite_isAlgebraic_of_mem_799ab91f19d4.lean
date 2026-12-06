-- Prove2me | Theorems.hex_c3.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_isAlgebraic_of_mem_799ab91f19d4
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_isAlgebraic_of_mem_799ab91f19d4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:31:54.400148+00:00
-- url     : https://prove2.me/theorems/c3bf3d0f-de3a-5c7d-aa81-fdbd32e4122a
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite is Algebraic of mem 799ab91f19d4: P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite is Algebraic of me
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite is Algebraic of mem 799ab91f19d4 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite is Algebraic of mem 799ab91f19d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L53-L60

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_fb.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveSectionQuotientFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_isAlgebraic_of_mem_799ab91f19d4 [CharZero Ω] (y : (Σ k, ι k) → Ω) (hP : IsArithVar (mCoordIdeal y) 1)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω} (hx : x ∈ ratioField y c) : IsAlgebraic ℚ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveSectionQuotientFinite».«isAlgebraic_of_mem» := P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_isAlgebraic_of_mem_799ab91f19d4
