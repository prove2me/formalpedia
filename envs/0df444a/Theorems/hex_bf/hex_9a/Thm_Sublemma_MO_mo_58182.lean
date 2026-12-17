-- Prove2me | Theorems.hex_bf.hex_9a.Thm_Sublemma_MO_mo_58182
-- name    : Sublemma.MO.mo_58182
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:52.203892+00:00
-- url     : https://prove2.me/theorems/bf9a11e0-91d9-5524-8100-ca4228fb56b6
-- title:
--   A closed formula for linear exponential sums
-- statement:
--   # A closed formula for linear exponential sums
--
--   For the degree-one case mentioned in the question, the inclusive sum from
--   N through N+M is a geometric sum. The parameter c may be taken to be
--   2πi times a real slope; the formula assumes its exponential is not 1.
--   The question asks about efficient computation in higher degrees.
--
--   Source: https://mathoverflow.net/questions/58182
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/58182

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_58182 : ∀ (c : ℂ) (N M : ℕ), Complex.exp c ≠ 1 →
  (∑ k ∈ Finset.Ico N (N+M+1), Complex.exp ((k : ℂ)*c)) =
    ((Complex.exp c)^(N+M+1) - (Complex.exp c)^N)/(Complex.exp c - 1) := by sorry
end Sublemma.MO
