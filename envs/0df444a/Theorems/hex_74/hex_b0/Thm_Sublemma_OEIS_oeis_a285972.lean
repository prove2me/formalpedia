-- Prove2me | Theorems.hex_74.hex_b0.Thm_Sublemma_OEIS_oeis_a285972
-- name    : Sublemma.OEIS.oeis_a285972
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:11.681233+00:00
-- url     : https://prove2.me/theorems/74b03060-41af-50c3-9e65-84303b88cddd
-- title:
--   A285972: {10->1}-transform of the Thue-Morse word A010060.
-- statement:
--   # A285972: {10->1}-transform of the Thue-Morse word A010060.
--
--   Source: https://oeis.org/A285972
--   Credit: @rickmanelius
--
--   Conjecture (R. J. Mathar, May 08 2017): a(n) = A285960(n-1).
--
--   Formalization notes:
--   * The Thue-Morse word A010060 has letters t(0), t(1), t(2), ... with t(i) the binary digit sum of
--     i taken mod 2 (the formula a(n) = A000120(n) mod 2 of A010060), here `tm i` with Mathlib's
--     `Nat.digits 2`. `tmWord L` is the list of its first L letters t(0), ..., t(L-1). It begins
--     0110100110010110..., as in the example of the entry.
--   * The {10->1}-transform replaces each occurrence of 10 by 1, scanning from left to right as the
--     StringReplace of the entry program does (`rep10`). Two occurrences of 10 never overlap, so the
--     transform deletes exactly the letters 0 that come right after a letter 1. Whether a letter is
--     deleted depends only on the letter before it, so the transform of the first L letters of the
--     Thue-Morse word is an initial segment of the transform of the whole word. Each output letter uses
--     at most two input letters, so the transform of the first 2n+2 letters has at least n+1 letters,
--     and `a n` reads letter n of the transform there (counting from 1, offset 1). The values a(1),
--     a(2), ... are 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, ..., matching the data.
--   * A285960 is the {01->1}-transform of the same word (`rep01`): each 01 is replaced by 1, which
--     deletes exactly the letters 0 that come right before a letter 1. On the first L letters every
--     output letter except possibly the last one is a letter of the transform of the whole word (the
--     last input letter may be a 0 that the next letter 1 deletes). The transform of the first 2m+4
--     letters has at least m+2 letters, so `A285960 m` reads letter m (offset 1) there. The values for
--     m = 1, 2, 3, ... are 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, ..., matching its data.
--   * A285960 has offset 1 and its entry gives no term A285960(0), so A285960(n-1) is a term only for
--     n ≥ 2, and the conjecture is stated for every n ≥ 2. (The first term a(1) = 0 is the first letter
--     of the Thue-Morse word, which no letter 1 precedes.)
-- source:
--   https://oeis.org/A285972

import Mathlib
import Definitions.hex_e3.hex_60.Def_Sublemma_Rem_oeis_a285972

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a285972 : ∀ n : ℕ, 2 ≤ n → a n = A285960 (n - 1) := by sorry
end Sublemma.OEIS
