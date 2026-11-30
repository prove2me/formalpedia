-- Prove2me | Theorems.hex_7c.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_holoOn_comp_chartSymm_d77e22df28af
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_holoOn_comp_chartSymm_d77e22df28af
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:02.649141+00:00
-- url     : https://prove2.me/theorems/7cf29652-34ff-5ceb-ba82-2fb0bccea0dc
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free analytic At holo On comp chart Symm d77e22df28af: P2 M Ground Theory Heights  Heights Lower Bound Free analytic At holo On comp chart Symm d77e22df
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free analytic At holo On comp chart Symm d77e22df28af construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free analytic At holo On comp chart Symm d77e22df28af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PRefAlongSheet.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PRefAlongSheet.lean#L11-L26

import Mathlib
import Definitions.hex_ba.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRefAlongSheet
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_9c.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRefAlongSheet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_holoOn_comp_chartSymm_d77e22df28af {e m : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas e X}
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : ReciprocityTheory.AnForm.M.IsCompatChart A ψ) {V : Set X}
    {F : X → ℂ} (hF : A.HoloOn V F) {g : (Fin m → ℂ) → Fin e → ℂ} {y : Fin m → ℂ} (hg : AnalyticAt ℂ g y)
    (hgy : g y ∈ ψ.target) (hV : ψ.symm (g y) ∈ V) :
    AnalyticAt ℂ (fun y' => F (ψ.symm (g y'))) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«analyticAt_holoOn_comp_chartSymm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_holoOn_comp_chartSymm_d77e22df28af
