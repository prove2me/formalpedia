-- Prove2me | Theorems.hex_81.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_exists_ne_zero_of_generatesOn_d28c3218ae70
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_exists_ne_zero_of_generatesOn_d28c3218ae70
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:45.199599+00:00
-- url     : https://prove2.me/theorems/81854e14-5fe5-555a-a708-50f6fc27c40c
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Graph exists ne zero of generates On d28c3218ae70: P2 M Ground Theory Heights  Heights Targets Lift Block Graph exists ne zero of generates On d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Graph exists ne zero of generates On d28c3218ae70 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Graph exists ne zero of generates On d28c3218ae70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L26-L31

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_68.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockGraph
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockGraph
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_exists_ne_zero_of_generatesOn_d28c3218ae70 [Fintype K] {r : ℕ} (y : (Σ k, ι k) → Ω) (n : K → ℤ) (v : Fin r → Ω)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (h : KH.GeneratesOn y n v) : ∃ j, v j ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockGraph».«exists_ne_zero_of_generatesOn» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_exists_ne_zero_of_generatesOn_d28c3218ae70
