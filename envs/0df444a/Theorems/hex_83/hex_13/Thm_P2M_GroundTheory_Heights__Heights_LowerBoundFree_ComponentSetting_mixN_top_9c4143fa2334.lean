-- Prove2me | Theorems.hex_83.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_mixN_top_9c4143fa2334
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_mixN_top_9c4143fa2334
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:42:17.573334+00:00
-- url     : https://prove2.me/theorems/83138f4d-a20a-5856-8bec-c89419b96c47
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting mix N top 9c4143fa2334: P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting mix N top 9c4143fa2334
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting mix N top 9c4143fa2334 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting mix N top 9c4143fa2334 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitTTop.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitTTop.lean#L10-L18

import Mathlib
import Definitions.hex_d2.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTTop
import Definitions.hex_d9.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNMixed
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_mixN_top_9c4143fa2334 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
    {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
    (X : ComponentSetting D O Lt) (B : ℕ) (t : ℝ) : X.mixN B (D.n + 1) t = arLimFun X.H X.S B t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ComponentSetting».«mixN_top» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_mixN_top_9c4143fa2334
