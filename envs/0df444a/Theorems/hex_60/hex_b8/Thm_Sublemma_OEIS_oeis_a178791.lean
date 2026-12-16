-- Prove2me | Theorems.hex_60.hex_b8.Thm_Sublemma_OEIS_oeis_a178791
-- name    : Sublemma.OEIS.oeis_a178791
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:12.708387+00:00
-- url     : https://prove2.me/theorems/60b86dd1-892e-55c0-8235-84b02d03f2ee
-- title:
--   A178791 and an alternating Apéry congruence
-- statement:
--   Write $A_k=\sum_{j=0}^k\binom{k}{j}^2\binom{k+j}{j}^2$, $a_n=\frac1n\sum_{k<n}(2k+1)(-1)^k A_k$ and $S_p=\sum_{k<p}(-1)^k A_k$. Is $a_n$ always integral for $n>0$, with $a_p\equiv p(\frac p3)\pmod{p^3}$ for primes $p>3$, and for primes $p$ does $S_p$ equal $4x^2-2p$ modulo $p^2$ when $p\equiv1\pmod3$ and $p=x^2+3y^2$, or zero modulo $p^2$ when $p\equiv2\pmod3$?
-- source:
--   https://oeis.org/A178791

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Basic
import Definitions.hex_f6.hex_d7.Def_Sublemma_Defs_oeis_a178791

set_option autoImplicit false

open Sublemma.Defs.oeis_a178791
open Problem

namespace Sublemma.OEIS
theorem oeis_a178791 : (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ weightedSum n) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      a p ≡ (p : ℤ) * legendreSym 3 p [ZMOD (p : ℤ) ^ 3]) ∧
    (∀ p : ℕ, ∀ x y : ℤ, p.Prime → p % 3 = 1 → (p : ℤ) = x ^ 2 + 3 * y ^ 2 →
      altSum p ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p % 3 = 2 →
      altSum p ≡ 0 [ZMOD (p : ℤ) ^ 2]) := by sorry
end Sublemma.OEIS
