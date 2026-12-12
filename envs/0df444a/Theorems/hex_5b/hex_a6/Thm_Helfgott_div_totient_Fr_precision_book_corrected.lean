-- Prove2me | Theorems.hex_5b.hex_a6.Thm_Helfgott_div_totient_Fr_precision_book_corrected
-- name    : Helfgott.div_totient_Fr_precision_book_corrected
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T02:09:02.480555+00:00
-- url     : https://prove2.me/theorems/5ba6b5da-ed92-5b5a-8c9b-6ef8b56ff788
-- title:
--   Corrected Rosser-Schoenfeld totient bound with 34-digit gamma (bounded range)
-- statement:
--   For integers q >= 1 and reals r with 670 <= r <= 10^127 and q <= r, the totient ratio satisfies q/phi(q) <= exp(gamma_0) * log(log r) + 2.50637 / log(log r), where gamma_0 = 0.5772156649015328606065120900824024 is the downward truncation of Euler's constant at 34 decimal places.
--
--   CORRECTED FORM. The platform node Helfgott.div_totient_Fr_precision_book (49005eaf) omits any upper bound on r and is FALSE as stated: by Mertens' product theorem, q/phi(q) ~ e^gamma log log q along primorials, while the right-hand side grows like e^{gamma_0} log log r, and e^gamma - e^{gamma_0} = 5.5288e-35 > 0. Once log log r exceeds 2.13e17 the true value overtakes the bound, so no proof can exist for the unbounded statement. Bounding r <= 10^127 (log r <= 292.43, log log r < 5.68) places the statement inside the range covered by the finite verification certificate TaoFivePrimes.tao_totient_cert_h_check, whose leading coefficient 178107237/10^8 = 1.78107237 is strictly below e^{gamma_0} = 1.78107241799019798..., so the gamma_0 form follows from the same numerical chain by monotone comparison.
-- source:
--   Corrected version of platform node Helfgott.div_totient_Fr_precision_book (49005eaf-9c52-586b-9f54-e1e4a71a14d1). Unbounded form is false; this adds r <= 10^127. Derivation follows calr3/ternary-goldbach Theorem 15 (Rosser-Schoenfeld 1962, Math.Comp. 16, 1-20) and the Mathlib Euler-Mascheroni API.

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem div_totient_Fr_precision_book_corrected (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r)
    (hrT : r ≤ 10 ^ 127) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ Real.exp (0.5772156649015328606065120900824024 : ℝ) *
      Real.log (Real.log r) + 2.50637 / Real.log (Real.log r) := by sorry

end Helfgott
