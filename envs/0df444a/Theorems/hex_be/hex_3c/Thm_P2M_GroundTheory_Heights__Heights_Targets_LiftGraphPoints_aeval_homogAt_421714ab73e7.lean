-- Prove2me | Theorems.hex_be.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_homogAt_421714ab73e7
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_homogAt_421714ab73e7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:08:21.069368+00:00
-- url     : https://prove2.me/theorems/be3c00b0-3da1-48c8-aabd-fcc14f02337c
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval homog At 421714ab73e7: P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval homog At 421714ab73e7
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval homog At 421714ab73e7 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval homog At 421714ab73e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L55-L58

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_homogAt_421714ab73e7 {S : Type} [CommRing S] (c : ∀ k, ι k) (M : ℕ) (F : MRing ι)
    (x : (Σ k, ι k) → S) (hx : ∀ k, x ⟨k, c k⟩ = 1) : aeval x (homogAt c M F) = aeval x F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphPoints».«aeval_homogAt» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_homogAt_421714ab73e7
