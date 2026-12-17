-- Prove2me | Theorems.hex_67.hex_35.Thm_Sublemma_MO_mo_331213
-- name    : Sublemma.MO.mo_331213
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:35.265567+00:00
-- url     : https://prove2.me/theorems/6735c343-1c93-54a7-95f9-7e59fa5e1ac5
-- title:
--   The pointwise convexity term behind the integral inequality
-- statement:
--   # The pointwise convexity term behind the integral inequality
--   The question asks how convexity is used in an integration-by-parts
--   inequality. In one dimension, the chain and product rules produce the
--   pointwise comparison below, provided the test function φ is nonnegative
--   and p'' is nonnegative. The extra term is φ p'' (u')².
--
--   Source: https://mathoverflow.net/questions/331213
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/331213

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_331213 : ∀ (p₁ p₂ u₁ φ φ₁ : ℝ), 0 ≤ φ → 0 ≤ p₂ →
    p₁*u₁*φ₁ ≤ u₁*(φ₁*p₁+φ*p₂*u₁) := by sorry
end Sublemma.MO
