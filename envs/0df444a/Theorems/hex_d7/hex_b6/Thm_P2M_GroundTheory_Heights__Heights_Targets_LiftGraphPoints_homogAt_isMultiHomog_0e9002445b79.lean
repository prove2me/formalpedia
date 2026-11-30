-- Prove2me | Theorems.hex_d7.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_homogAt_isMultiHomog_0e9002445b79
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_homogAt_isMultiHomog_0e9002445b79
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:12.823133+00:00
-- url     : https://prove2.me/theorems/d7b65bf2-8f97-5dfc-bc55-6f9d17ffa7b1
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Points homog At is Multi Homog 0e9002445b79: P2 M Ground Theory Heights  Heights Targets Lift Graph Points homog At is Multi Homog 0e9002445b79
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Points homog At is Multi Homog 0e9002445b79 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Points homog At is Multi Homog 0e9002445b79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L43-L53

import Mathlib
import Definitions.hex_eb.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphPoints
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftGraphPoints
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_homogAt_isMultiHomog_0e9002445b79 (c : ∀ k, ι k) (M : ℕ) (F : MRing ι)
    (hM : ∀ m ∈ F.support, ∀ k, ∑ i, m ⟨k, i⟩ ≤ M) : IsMultiHomog (homogAt c M F) (fun _ => M) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphPoints».«homogAt_isMultiHomog» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_homogAt_isMultiHomog_0e9002445b79
