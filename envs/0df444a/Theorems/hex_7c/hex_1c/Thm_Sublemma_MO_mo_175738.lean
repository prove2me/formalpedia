-- Prove2me | Theorems.hex_7c.hex_1c.Thm_Sublemma_MO_mo_175738
-- name    : Sublemma.MO.mo_175738
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:14.671488+00:00
-- url     : https://prove2.me/theorems/7c1cb8c8-cb69-5c3b-99b1-401d1e9f2ab8
-- title:
--   A fixed element in a rank-two abelian 2-group
-- statement:
--   # A fixed element in a rank-two abelian 2-group
--   The question observes that every automorphism fixes a₁^(2^(k₁-1)) when
--   k₁ > k₂. This proves the example k₁ = 2, k₂ = 1: every automorphism of
--   ℤ/4ℤ × ℤ/2ℤ fixes (2,0).
--
--   Source: https://mathoverflow.net/questions/175738
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/175738

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_175738 : ∀ f : (ZMod 4 × ZMod 2) ≃+ (ZMod 4 × ZMod 2),
    f (2,0) = (2,0) := by sorry
end Sublemma.MO
