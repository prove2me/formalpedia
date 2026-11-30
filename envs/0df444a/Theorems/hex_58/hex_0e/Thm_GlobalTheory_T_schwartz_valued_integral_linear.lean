-- Prove2me | Theorems.hex_58.hex_0e.Thm_GlobalTheory_T_schwartz_valued_integral_linear
-- name    : GlobalTheory.T.schwartz_valued_integral_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:35:11.239947+00:00
-- url     : https://prove2.me/theorems/580e2b72-35a1-4840-8fbb-9850f71ef545
-- title:
--   T: schwartz valued integral linear
-- statement:
--   The T construction uses the schwartz valued integral linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinearStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinearStatement.lean#L6-L14

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Mathlib
import Definitions.hex_22.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_valued_integral_linear : ∀ {D₁ D₂ Ω₁ Ω₂ : Type} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (m₁ : Measure Ω₁) (m₂ : Measure Ω₂) [IsFiniteMeasure m₁] [SFinite m₂]
    (G : SchwartzMap D₁ ℂ → Ω₁ → Ω₂ → SchwartzMap D₂ ℂ),
    (∀ (a b : ℂ) (f f' : SchwartzMap D₁ ℂ) k l, G (a • f + b • f') k l = a • G f k l + b • G f' k l) →
    (∀ f (n : ℕ) (y : D₂), StronglyMeasurable (Function.uncurry fun k l => iteratedFDeriv ℝ n (⇑(G f k l)) y)) →
    (∀ a n : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ) (w : Ω₂ → ℝ), Integrable w m₂ ∧
      ∀ f k l, SchwartzMap.seminorm ℂ a n (G f k l) ≤ C * w l * (s.sup (schwartzSeminormFamily ℂ D₁ ℂ)) f) →
    ∃ T : SchwartzMap D₁ ℂ →L[ℂ] SchwartzMap D₂ ℂ, ∀ f, ⇑(T f) = fun y => ∫ k, ∫ l, G f k l y ∂m₂ ∂m₁ := by sorry
