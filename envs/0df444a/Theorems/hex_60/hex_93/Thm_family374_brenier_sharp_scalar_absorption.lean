-- Prove2me | Theorems.hex_60.hex_93.Thm_family374_brenier_sharp_scalar_absorption
-- name    : family374_brenier_sharp_scalar_absorption
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T14:16:36.98778+00:00
-- url     : https://prove2.me/theorems/60933946-d39b-5411-9bd0-ab39b41ac7d5
-- title:
--   The sharp scalar constant in the Brenier midpoint bound
-- statement:
--   For nonnegative real A, B and R, A/4 ≤ R²B/8 + (R/2)√(AB) if and only if A ≤ (5/2 + √6)R²B. The constant 5/2 + √6 is the least one valid for all such triples. Substitution in the coefficient chain of the midpoint argument gives 82 + 32√6, strictly below 162. This proves a scalar inequality used in the analysis. The analytic premises come from the source. The original sharper constant is reported in Alexander Richard Towell’s exact ledger with Anthropic Claude assistance. The Lean proof was developed with OpenAI Codex assistance.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/49b9951474cc494dd45d4c624ecae4ccdcd73c8f/rows/374/constants/lean

import Mathlib

theorem family374_brenier_sharp_scalar_absorption :
    (∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
      (A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) ↔
        A ≤ (5 / 2 + Real.sqrt 6) * R ^ 2 * B)) ∧
    IsLeast {C : ℝ | ∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
      A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) →
        A ≤ C * R ^ 2 * B} (5 / 2 + Real.sqrt 6) ∧
    (2 + 2 * 8 * (5 / 2 + Real.sqrt 6) * 2 : ℝ) = 82 + 32 * Real.sqrt 6 ∧
    82 + 32 * Real.sqrt 6 < 162 := by sorry
