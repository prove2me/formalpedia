-- Prove2me | Theorems.hex_a9.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_isMultiHomog_of_pullWeight_7055f7288bee
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_isMultiHomog_of_pullWeight_7055f7288bee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:19.341796+00:00
-- url     : https://prove2.me/theorems/a997c05a-a68c-5e63-9fc4-29395190c0f1
-- title:
--   P2 M Ground Theory Heights  Heights Inter Pullback Elimination is Multi Homog of pull Weight 7055f7288bee: P2 M Ground Theory Heights  Heights Inter Pullback Elimination is Multi Homog of pull Weight
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Pullback Elimination is Multi Homog of pull Weight 7055f7288bee construction uses the P2 M Ground Theory Heights  Heights Inter Pullback Elimination is Multi Homog of pull Weight 7055f7288bee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L48-L61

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

theorem P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_isMultiHomog_of_pullWeight_7055f7288bee {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : IsBlockMap κ v)
    {f : MRing ι} {D : K' → ℕ} (hf : IsWeightedHomogeneous (pullWeight v) f D) :
    IsMultiHomog f (fun k => D (κ k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PullbackElimination».«isMultiHomog_of_pullWeight» := P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_isMultiHomog_of_pullWeight_7055f7288bee
