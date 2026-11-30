-- Prove2me | Theorems.hex_6a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_eval_eq_zero_9e93926dd36b
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_eval_eq_zero_9e93926dd36b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:50.330806+00:00
-- url     : https://prove2.me/theorems/6a260419-30a2-5d07-b2d3-1c3e02f5231a
-- title:
--   P2 M Ground Theory Heights  Heights Inter Pullback Elimination eval eq zero 9e93926dd36b: P2 M Ground Theory Heights  Heights Inter Pullback Elimination eval eq zero 9e93926dd36b
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Pullback Elimination eval eq zero 9e93926dd36b construction uses the P2 M Ground Theory Heights  Heights Inter Pullback Elimination eval eq zero 9e93926dd36b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L218-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/IsMultiHomogOfPullWeight.lean#L218-L237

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
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_eval_eq_zero_9e93926dd36b {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {g : MRing ι'} {d : K' → ℕ}
    (c : ∀ k', ι' k') {r : ℕ} {a : ℕ → MRing ι}
    (hE : ∑ i ∈ Finset.range (r + 1),
        rename v (a i) * (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (r - i)) ∈ P')
    {z' : (Σ k', ι' k') → ℂ} (hz' : z' ∈ mcPts P') (hgz : eval z' (map (Int.castRingHom ℂ) g) = 0)
    (hz : ∀ k', z' ⟨k', c k'⟩ ≠ 0) :
    eval (fun p => z' (v p)) (map (Int.castRingHom ℂ) (a 0)) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PullbackElimination».«eval_eq_zero» := P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_eval_eq_zero_9e93926dd36b
