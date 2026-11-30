-- Prove2me | Theorems.hex_49.hex_8c.Thm_GlobalTheory_ParamSchwartz_iteratedIntegral_clm
-- name    : GlobalTheory.ParamSchwartz.iteratedIntegral_clm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:50.322508+00:00
-- url     : https://prove2.me/theorems/498c1746-3493-4fea-928c-24f3f3550e48
-- title:
--   Param Schwartz: iterated Integral clm
-- statement:
--   The Param Schwartz construction uses the iterated Integral clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L71-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L71-L147

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz

theorem GlobalTheory.ParamSchwartz.iteratedIntegral_clm : ∀ {D₁ D₂ Ω₁ Ω₂ : Type} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (m₁ : Measure Ω₁) (m₂ : Measure Ω₂) [IsFiniteMeasure m₁] [SFinite m₂]
    (G : SchwartzMap D₁ ℂ → Ω₁ → Ω₂ → SchwartzMap D₂ ℂ),
    (∀ (a b : ℂ) (f f' : SchwartzMap D₁ ℂ) k l, G (a • f + b • f') k l = a • G f k l + b • G f' k l) →
    (∀ f (n : ℕ) (y : D₂), StronglyMeasurable (Function.uncurry fun k l => iteratedFDeriv ℝ n (⇑(G f k l)) y)) →
    (∀ a n : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ) (w : Ω₂ → ℝ), Integrable w m₂ ∧
      ∀ f k l, SchwartzMap.seminorm ℂ a n (G f k l) ≤ C * w l * (s.sup (schwartzSeminormFamily ℂ D₁ ℂ)) f) →
    ∃ T : SchwartzMap D₁ ℂ →L[ℂ] SchwartzMap D₂ ℂ, ∀ f, ⇑(T f) = fun y => ∫ k, ∫ l, G f k l y ∂m₂ ∂m₁ := by sorry
