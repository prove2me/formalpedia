-- Prove2me | Theorems.hex_d4.hex_33.Thm_Sublemma_MO_mo_59432
-- name    : Sublemma.MO.mo_59432
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:29.133485+00:00
-- url     : https://prove2.me/theorems/d4339eed-2ad8-5101-b890-a37dd2f57753
-- title:
--   Sumset size bounds for finite sets of integers
-- statement:
--   # Sumset size bounds for finite sets of integers
--
--   Source: https://mathoverflow.net/questions/59432
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   The question opens with the elementary bounds for a finite set `A` of integers with `n` elements:
--   `2n - 1 <= |A + A| <= n (n + 1) / 2`. The growth exponent asked about afterwards is not
--   formalized; only these two stated bounds are.
--
--   Formalization notes:
--   * `A` is a nonempty `Finset ℤ`; `n = A.card`. The upper bound `|A+A| <= n(n+1)/2` is written
--     without division as `2 * |A+A| <= n * (n+1)` (equivalent, since `n(n+1)` is even).
--   * Controls: `A = {0, 1, 2}` gives `A + A = {0,...,4}` with `5 = 2*3 - 1`; `A = {1, 2, 4}` gives
--     `6 = 3*4/2` sums.
-- source:
--   https://mathoverflow.net/questions/59432

import Mathlib

set_option autoImplicit false

open Pointwise

namespace Sublemma.MO
theorem mo_59432 : ∀ A : Finset ℤ, A.Nonempty →
    2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1) := by sorry
end Sublemma.MO
