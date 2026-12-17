-- Prove2me | Theorems.hex_ac.hex_84.Thm_Sublemma_OEIS_oeis_a308815
-- name    : Sublemma.OEIS.oeis_a308815
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:44.287371+00:00
-- url     : https://prove2.me/theorems/ac846186-a161-59d3-96fa-96ab110e4643
-- title:
--   A308815: `16^n * Sum_{i=0..n} (-2)^i * binomial(n, i) * Catalan(2n-i)`
-- statement:
--   # A308815: `16^n * Sum_{i=0..n} (-2)^i * binomial(n, i) * Catalan(2n-i)`
--
--   Source: https://oeis.org/A308815 (OEIS Foundation, CC BY-SA 4.0).
--   Credit: @mbilenko03
--
--   Offset `0`, data `1, 0, 512, 32768, 3014656, 285212672, 28521267200, ...`.
--
--   Note on the sign: the OEIS name prints `a(n) = 16^n*Sum_{i=0..n} 2^i*binomial(n, i)*Catalan(2*n-i)`,
--   but that formula gives `1, 64, 10752, ...`, which does not match the listed data. The data, and
--   the conjectured recurrence below, match `(-2)^i` in place of `2^i` (for example
--   `a(1) = 16*(Catalan(2) - 2*Catalan(1)) = 0`). We formalize the sequence with the sign `(-2)^i`
--   that matches the data.
--
--   Conjecture (R. J. Mathar, Jan 27 2020): `a(n)` is D-finite with recurrence
--   `n*(2*n+1)*a(n) -32*(9*n-4)*(n-1)*a(n-1) +1024*(3*n^2-23*n+29)*a(n-2)
--    +65536*(n-2)*(2*n-5)*a(n-3) = 0`, for `n ≥ 3` (the indices where `a(n-3)` is defined).
-- source:
--   https://oeis.org/A308815 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib
import Definitions.hex_c4.hex_dc.Def_Sublemma_Rem_oeis_a308815

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a308815 :
    ∀ n : ℕ, 3 ≤ n →
      (n : ℤ) * (2 * n + 1) * a n - 32 * (9 * (n : ℤ) - 4) * (n - 1) * a (n - 1)
        + 1024 * (3 * (n : ℤ) ^ 2 - 23 * n + 29) * a (n - 2)
        + 65536 * ((n : ℤ) - 2) * (2 * n - 5) * a (n - 3) = 0 := by sorry
end Sublemma.OEIS
