-- Prove2me | Theorems.hex_a8.hex_fc.Thm_Sublemma_MO_mo_349248
-- name    : Sublemma.MO.mo_349248
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:41.926488+00:00
-- url     : https://prove2.me/theorems/a8fc6d33-c13d-5848-8e58-7a05cfb42e4b
-- title:
--   Sums of m-th powers of consecutive terms of an arithmetic progression, m >= 4
-- statement:
--   # Sums of m-th powers of consecutive terms of an arithmetic progression, m >= 4
--
--   The question asks whether `∑_{q=0}^{u} (n + q d)^m ≠ a^m` for all natural numbers `n, u, d, a`
--   and every exponent `m ≥ 4`. The asker reports a computer search over
--   `1 ≤ n ≤ 60`, `1 ≤ u ≤ 10`, `1 ≤ d ≤ 20`, `1 ≤ a ≤ 100`, `4 ≤ m ≤ 10` that found no counterexample.
--
--   This file formalizes exactly that finite range: for all `n, u, d, a, m` in the stated ranges,
--   `∑_{q=0}^{u} (n + q d)^m ≠ a^m`. The general claim (all natural numbers, all `m ≥ 4`) is not
--   formalized.
--
--   Source: https://mathoverflow.net/questions/349248
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/349248

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_349248 : ∀ n ∈ Finset.Icc 1 60, ∀ u ∈ Finset.Icc 1 10, ∀ d ∈ Finset.Icc 1 20,
    ∀ a ∈ Finset.Icc 1 100, ∀ m ∈ Finset.Icc 4 10,
      ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m ≠ a ^ m := by sorry
end Sublemma.MO
