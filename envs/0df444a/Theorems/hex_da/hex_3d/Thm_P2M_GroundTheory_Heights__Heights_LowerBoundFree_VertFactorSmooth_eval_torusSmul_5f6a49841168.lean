-- Prove2me | Theorems.hex_da.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_eval_torusSmul_5f6a49841168
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_eval_torusSmul_5f6a49841168
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:51.446132+00:00
-- url     : https://prove2.me/theorems/da3d2660-0dc4-5849-97ff-ba818eeb5d55
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth eval torus Smul 5f6a49841168: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth eval torus Smul 5f6a498411
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth eval torus Smul 5f6a49841168 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth eval torus Smul 5f6a49841168 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L133-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L133-L148

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_eval_torusSmul_5f6a49841168 {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) (c : K → ℂ)
    (z : (Σ k, ι k) → ℂ) :
    eval (torusSmul c z) (map (Int.castRingHom ℂ) g) =
      (∏ k, c k ^ d k) * eval z (map (Int.castRingHom ℂ) g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«eval_torusSmul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_eval_torusSmul_5f6a49841168
