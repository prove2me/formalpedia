-- Prove2me | Theorems.hex_53.hex_ad.Thm_family059_finite_rational_product_relation
-- name    : family059_finite_rational_product_relation
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T11:32:37.091128+00:00
-- url     : https://prove2.me/theorems/53ad4862-edf1-5e88-bc95-89174c0dc5c8
-- title:
--   The explicit finite rational product relation of Family 059
-- statement:
--   At d=3^11 there are finitely supported integer coefficients e_b on the indices 0<2b<d with 3 not dividing b. Their sum is positive, and the rational products with factors (d−b)/b and ((2d+b)(2d−b))/((3d−b)(d+b)), raised to these signed exponents, are both one. The proof checks the manuscript’s supplied 849 coefficients. OpenAI supplied the witness and Lemma seed:product. Alexander Richard Towell contributed the independent arithmetic certificate and Lean verification with substantial OpenAI Codex assistance. Pico, operated by Håkon Åmdal, supplied the predecessor sieve check and maintainer replay. This is the finite arithmetic lemma. See https://github.com/piiiico/openai-math-counterexamples/pull/21.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/f5ed28e2151db0412c3a2b39131f444caa5f71a9/rows/059/gcd/lean

import Mathlib

theorem family059_finite_rational_product_relation :
    let d : ℕ := 3 ^ 11
    ∃ e : ℕ →₀ ℤ, (∀ b ∈ e.support, 0 < 2 * b ∧ 2 * b < d ∧ b % 3 ≠ 0) ∧
      0 < e.sum (fun _ z => z) ∧
      e.prod (fun b z => (((d : ℚ) - b) / b) ^ z) = 1 ∧
      e.prod (fun b z =>
        (((2 * (d : ℚ) + b) * (2 * (d : ℚ) - b)) /
          ((3 * (d : ℚ) - b) * (d + (b : ℚ)))) ^ z) = 1 := by sorry
