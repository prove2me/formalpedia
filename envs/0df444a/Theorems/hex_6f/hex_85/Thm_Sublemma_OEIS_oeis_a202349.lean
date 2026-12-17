-- Prove2me | Theorems.hex_6f.hex_85.Thm_Sublemma_OEIS_oeis_a202349
-- name    : Sublemma.OEIS.oeis_a202349
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:22.200341+00:00
-- url     : https://prove2.me/theorems/6f85b98b-b8dd-55db-83bb-03bf848ee855
-- title:
--   A202349: Lexicographically earliest sequence such that the sequence and its first and second
-- statement:
--   # A202349: Lexicographically earliest sequence such that the sequence and its first and second
--   differences share no terms, and the 3rd differences are equal to the original sequence
--
--   Source: https://oeis.org/A202349
--
--   Question (from the entry): "Is it a theorem that, if x,y,z = 1,3,9, the sequence has the
--   desired properties, or is it just a conjecture?" - N. J. A. Sloane, Jun 21 2016.
--   Here x, y, z are the first three terms (Giovanni Resta, Jun 21 2016: "The sequence is
--   completely determined by its first 3 terms."). A proof sketch is in the entry (Charlie Neder,
--   Jan 10 2019).
--
--   Formalization notes.
--   * `a` is indexed from 0 here: `a n` is the OEIS term a(n+1) (OEIS offset 1).
--   * `a` starts 1, 3, 9 and its third differences equal the sequence:
--     `a(n+3) - 3 a(n+2) + 3 a(n+1) - a(n) = a(n)`, i.e. `a(n+3) = 3 a(n+2) - 3 a(n+1) + 2 a(n)`,
--     which is the recurrence of the entry. Values are integers (`ℤ`), so the differences are
--     exact.
--   * `d1 n = a(n+1) - a(n)` is the first difference, `d2 n = d1(n+1) - d1(n)` the second and
--     `d3` the third.
--   * "The desired properties": the third differences equal the sequence, and the sequence, its
--     first differences and its second differences share no terms, i.e. no value occurs in two of
--     these three sequences.
-- source:
--   https://oeis.org/A202349

import Mathlib
import Definitions.hex_86.hex_2d.Def_Sublemma_Rem_oeis_a202349

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a202349 : (∀ n, d3 n = a n) ∧
    ∀ i j : ℕ, a i ≠ d1 j ∧ a i ≠ d2 j ∧ d1 i ≠ d2 j := by sorry
end Sublemma.OEIS
