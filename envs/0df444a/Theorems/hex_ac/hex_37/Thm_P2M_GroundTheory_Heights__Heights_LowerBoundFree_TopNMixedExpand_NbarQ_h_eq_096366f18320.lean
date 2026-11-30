-- Prove2me | Theorems.hex_ac.hex_37.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_NbarQ_h_eq_096366f18320
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_NbarQ_h_eq_096366f18320
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:32.34132+00:00
-- url     : https://prove2.me/theorems/ac378b35-19ab-51d4-a3fd-70259b1c8f00
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand Nbar Q h eq 096366f18320: P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand Nbar Q h eq 096366f18320
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand Nbar Q h eq 096366f18320 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Top NMixed Expand Nbar Q h eq 096366f18320 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNMixedExpand.lean#L32-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNMixedExpand.lean#L32-L67

import Mathlib
import Definitions.hex_d9.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNMixed
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_0f.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNMixedExpand
import Theorems.hex_85.hex_56.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_NbarQ_h_eq_4675776f114b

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.TopNMixedExpand
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_NbarQ_h_eq_096366f18320 (X : ComponentSetting D O Lt) (B p q : ℕ) (t : ℝ)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    (X.NbarQ B p q t).h z = (muReg X.H X.S B t).h z ^ q * D.A'.h z ^ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TopNMixedExpand».«NbarQ_h_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNMixedExpand_NbarQ_h_eq_096366f18320
