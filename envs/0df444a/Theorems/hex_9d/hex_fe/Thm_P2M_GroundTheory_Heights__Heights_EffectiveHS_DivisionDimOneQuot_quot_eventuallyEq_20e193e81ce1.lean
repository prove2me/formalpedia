-- Prove2me | Theorems.hex_9d.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_eventuallyEq_20e193e81ce1
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_eventuallyEq_20e193e81ce1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:49.788945+00:00
-- url     : https://prove2.me/theorems/9dfe8b52-c7a3-4855-a001-8566df987b1c
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot eventually Eq 20e193e81ce1: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot eventually Eq 20e193
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot eventually Eq 20e193e81ce1 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot eventually Eq 20e193e81ce1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L229-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L229-L262

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_eventuallyEq_20e193e81ce1 {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) {j : Fin X.A.n} {x₀ : X.U}
    (hx₀j : x₀ ∈ (X.A.chart j).source) {Q : ℂ → ℂ}
    (hQ : AnalyticAt ℂ Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x₀)))
    (hFQ : ∀ᶠ x in 𝓝 x₀, F (chartIdx X.A x₀) x =
        Z.s 0 (chartIdx X.A x₀) x ^ m * Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x)))
    (hne : ∀ᶠ x in 𝓝[≠] x₀, Z.s 0 (chartIdx X.A x₀) x ≠ 0) (hs0 : Z.s 0 j x₀ = 0) :
    quot X (Z.s 0) F m j =ᶠ[𝓝 x₀] locQ X Q j (chartIdx X.A x₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«quot_eventuallyEq» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_eventuallyEq_20e193e81ce1
