-- Prove2me | Theorems.hex_6d.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_rename_component_74bf7efb0e1c
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_rename_component_74bf7efb0e1c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:22.158534+00:00
-- url     : https://prove2.me/theorems/6d4d55df-78a7-5109-b7e5-4264743362f9
-- title:
--   P2 M Ground Theory Heights  Heights Inter Pullback Elimination rename component 74bf7efb0e1c: P2 M Ground Theory Heights  Heights Inter Pullback Elimination rename component 74bf7efb0e1c
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Pullback Elimination rename component 74bf7efb0e1c construction uses the P2 M Ground Theory Heights  Heights Inter Pullback Elimination rename component 74bf7efb0e1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L65-L70

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.PullbackElimination
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_rename_component_74bf7efb0e1c (v : (Σ k, ι k) → (Σ k', ι' k')) (D : K' → ℕ) (f : MRing ι) :
    rename v (weightedHomogeneousComponent (pullWeight v) D f) =
      weightedHomogeneousComponent (LocRingPow.multiDegWeight ι') D (rename v f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PullbackElimination».«rename_component» := P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_rename_component_74bf7efb0e1c
