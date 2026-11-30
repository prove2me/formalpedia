-- Prove2me | Theorems.hex_b9.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepLocal_pow_twist_6e0971bfdec2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepLocal_pow_twist_6e0971bfdec2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:25:16.452465+00:00
-- url     : https://prove2.me/theorems/b9286d5e-f2bc-5c0b-b7d4-17a5960ef92f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Local pow twist 6e0971bfdec2: P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Local pow twist 6e0971bfdec2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Local pow twist 6e0971bfdec2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Local pow twist 6e0971bfdec2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepLocal.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepLocal.lean#L28-L33

import Mathlib
import Definitions.hex_76.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepLocal
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
import Definitions.hex_40.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSpanStepLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepLocal

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepLocal_pow_twist_6e0971bfdec2 {K : Type*} [Fintype K] {ι : K → Type*} {Ω : Type*} [Field Ω] (y : (Σ k, ι k) → Ω)
    (a : K → ℤ) (c : ∀ k, ι k) (g w : Ω) (n : ℕ) :
    g * w ^ n * ∏ k, y ⟨k, c k⟩ ^ (-((n : ℤ) * a k)) = g * (w * ∏ k, y ⟨k, c k⟩ ^ (-a k)) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SpanStepLocal».«pow_twist» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepLocal_pow_twist_6e0971bfdec2
