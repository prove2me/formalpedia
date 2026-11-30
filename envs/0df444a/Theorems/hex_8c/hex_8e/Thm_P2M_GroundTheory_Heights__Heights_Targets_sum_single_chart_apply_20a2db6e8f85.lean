-- Prove2me | Theorems.hex_8c.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Targets_sum_single_chart_apply_20a2db6e8f85
-- name    : P2M_GroundTheory_Heights__Heights_Targets_sum_single_chart_apply_20a2db6e8f85
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:46:23.012269+00:00
-- url     : https://prove2.me/theorems/8c8e8734-c6d7-5d29-90c6-2d6b6f1a2a16
-- title:
--   P2 M Ground Theory Heights  Heights Targets sum single chart apply 20a2db6e8f85: P2 M Ground Theory Heights  Heights Targets sum single chart apply 20a2db6e8f85
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets sum single chart apply 20a2db6e8f85 construction uses the P2 M Ground Theory Heights  Heights Targets sum single chart apply 20a2db6e8f85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveCountObjects.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveCountObjects.lean#L39-L49

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_a6.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsPointVertRSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]
open Classical

theorem P2M_GroundTheory_Heights__Heights_Targets_sum_single_chart_apply_20a2db6e8f85 (k' : K) (j : ι k') (b : ℕ) (k : K) :
    ∑ i, (Finsupp.single (⟨k', j⟩ : Σ k, ι k) b) ⟨k, i⟩ = if k' = k then b else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«sum_single_chart_apply» := P2M_GroundTheory_Heights__Heights_Targets_sum_single_chart_apply_20a2db6e8f85
