-- Prove2me | Theorems.hex_54.hex_a8.Thm_Erdos4_uniformPrimeError_le_four_mul_div_of_sq_le
-- name    : Erdos4.uniformPrimeError_le_four_mul_div_of_sq_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:26:38.0818+00:00
-- url     : https://prove2.me/theorems/54a8942d-a5e2-510f-83c1-4e8691fc4886
-- title:
--   An elementary uniform bound for the moving prime error
-- statement:
--   For natural numbers $x$ and $q$, with $1\le q$ and $q^2\le x$, set
--   $$E_\infty(x;q)=\sup_{t\in\mathbb N,\ t\le x}\ \sup_{(a,q)=1}
--    \left|\pi(t;q,a)-\frac{\pi(t)}{\varphi(q)}\right|.$$
--   Here \(\pi(t;q,a)\) counts primes at most $t$ in the residue class $a\pmod q$, and the supremum over cutoffs is over natural numbers.
--
--   Then
--   $$E_\infty(x;q)\le\frac{4x}{q}.$$
--
--   This is an elementary uniform majorant for Maynard's moving error in (6.27). It does not assert the averaged Bombieri–Vinogradov estimate or the divisor-weighted estimate (6.28), and it retains the ordinary $\pi(t)$ main term rather than replacing it by a logarithmic integral.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, equation (6.27) and the trivial bound used before (6.28), p. 13; elementary AP counting and Chebyshev estimates.

import Definitions.hex_cf.hex_7f.Def_EH_Basic

set_option autoImplicit false

namespace Erdos4

theorem uniformPrimeError_le_four_mul_div_of_sq_le (x q : ℕ) (hq : 1 ≤ q) (hqx : q * q ≤ x) :
    (⨆ t : {t : ℕ // t ≤ x}, ElliottHalberstam.E t q) ≤
      4 * (x : ℝ) / (q : ℝ) := by
  sorry
