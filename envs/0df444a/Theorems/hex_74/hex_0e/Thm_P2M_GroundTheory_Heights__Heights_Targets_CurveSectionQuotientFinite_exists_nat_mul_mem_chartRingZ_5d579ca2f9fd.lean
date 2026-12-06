-- Prove2me | Theorems.hex_74.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_exists_nat_mul_mem_chartRingZ_5d579ca2f9fd
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_exists_nat_mul_mem_chartRingZ_5d579ca2f9fd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:32:07.921049+00:00
-- url     : https://prove2.me/theorems/740e9067-3903-5971-951c-c5da472407f8
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite exists nat mul mem chart Ring Z 5d579ca2f9fd: P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite exists
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite exists nat mul mem chart Ring Z 5d579ca2f9fd construction uses the P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite exists nat mul mem chart Ring Z 5d579ca2f9fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L62-L69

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
import Theorems.hex_d8.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_chartRingZ_f5bcb5975636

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_exists_nat_mul_mem_chartRingZ_5d579ca2f9fd [CharZero Ω] (y : (Σ k, ι k) → Ω) (hP : IsArithVar (mCoordIdeal y) 1)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {q : Ω} (hq : q ∈ ratioField y c) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : Ω) * q ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveSectionQuotientFinite».«exists_nat_mul_mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_exists_nat_mul_mem_chartRingZ_5d579ca2f9fd
