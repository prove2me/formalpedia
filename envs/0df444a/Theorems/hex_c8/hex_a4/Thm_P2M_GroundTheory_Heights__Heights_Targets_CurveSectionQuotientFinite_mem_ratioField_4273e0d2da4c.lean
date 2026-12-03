-- Prove2me | Theorems.hex_c8.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_mem_ratioField_4273e0d2da4c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_mem_ratioField_4273e0d2da4c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:31:46.266769+00:00
-- url     : https://prove2.me/theorems/c8a45f36-5b9a-507f-b3c0-9b7e78791fb9
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite mem ratio Field 4273e0d2da4c: P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite mem ratio Field 4273e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite mem ratio Field 4273e0d2da4c construction uses the P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite mem ratio Field 4273e0d2da4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L45-L51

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_mem_ratioField_4273e0d2da4c [CharZero Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {b : Ω}
    (hb : b ∈ chartRingZ y c) : b ∈ ratioField y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveSectionQuotientFinite».«mem_ratioField» := P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_mem_ratioField_4273e0d2da4c
