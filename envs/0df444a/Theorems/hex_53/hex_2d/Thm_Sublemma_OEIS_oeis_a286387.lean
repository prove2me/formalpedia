-- Prove2me | Theorems.hex_53.hex_2d.Thm_Sublemma_OEIS_oeis_a286387
-- name    : Sublemma.OEIS.oeis_a286387
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:22.297257+00:00
-- url     : https://prove2.me/theorems/532d31d3-e0e1-5f86-940f-40c07367df82
-- title:
--   OEIS A286387 (Stern's diatomic sequence at squares) is constant on the classes of A103391
-- statement:
--   # OEIS A286387 (Stern's diatomic sequence at squares) is constant on the classes of A103391
--
--   Source: https://oeis.org/A286387
--   Credit: @kristianstoyl
--
--   A286387 (offset 0): `a(n) = A002487(n^2)`, data 0, 1, 1, 4, 1, 7, 4, 9, 1, 14, 7, 13, 4, 29, ...
--
--   The conjecture (comment in the entry):
--   "Conjecture: For all i >= 0, j >= 0: A103391(1+i) = A103391(1+j) => a(i) = a(j). This would be
--   an implication of observation made at A286377, which has been checked up to n=2048."
--
--   Definitions.
--   * A002487 is Stern's diatomic sequence: `stern 0 = 0`, `stern 1 = 1`, `stern (2n) = stern n`,
--     `stern (2n+1) = stern n + stern (n+1)` (same definition as in the merged statements
--     `oeis-a002487` and `oeis-a007306`).
--   * A103391 (offset 1; the "even" fractal sequence 1, 2, 2, 3, 2, 4, 3, 5, 2, 6, 4, 7, ...) is
--     defined by the formula of its entry, `a(1) = 1` and `a(n) = ((n-1)/2^v + 3)/2` for `n > 1`,
--     where `2^v` is the highest power of 2 dividing `n - 1` (Mathematica program of Amiram Eldar;
--     equivalently `a(n) = A003602(n-1) + 1`, Benoit Cloitre). Both divisions are exact for `n > 1`.
--     The value given to `A103391 0` is irrelevant: only arguments `1 + i ≥ 1` occur.
--
--   Checks (`#eval`): `a` reproduces all 91 terms of the DATA section of A286387 and `A103391`
--   reproduces all 105 terms of the DATA section of A103391.
--
--   Reading: the quantifiers are exactly those of the comment, over all `i, j : ℕ` (including 0).
-- source:
--   https://oeis.org/A286387

import Mathlib
import Definitions.hex_c6.hex_f8.Def_Sublemma_Rem_oeis_a286387

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a286387 : ∀ i j : ℕ, A103391 (1 + i) = A103391 (1 + j) → a i = a j := by sorry
end Sublemma.OEIS
