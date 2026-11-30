-- Prove2me | Theorems.hex_91.hex_34.Thm_TaoFivePrimes_rosser_schoenfeld_theta_lower_mid_lower_cert122
-- name    : TaoFivePrimes.rosser_schoenfeld_theta_lower_mid_lower_cert122
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-08T10:14:58.214776+00:00
-- url     : https://prove2.me/theorems/913458f9-7522-4107-bea7-5a7eba8db151
-- title:
--   Rosser--Schoenfeld (3.14) finite range $10^8\le t\le 10^9$: certificate segment 122 of 151
-- statement:
--   Let $\theta(x)=\sum_{p\le x}\log p$ be the Chebyshev theta function ($p$ prime, $\log$ natural), and suppose the integer $B=896343326845943621413$ satisfies $B/2^{40}\le\theta(815255994)$.
--
--   Then for every integer $n$ with $815255994\le n\le 821378671$,
--
--   $$
--   (n+1)-10\sqrt{n+1}\le\theta(n),
--   $$
--
--   and moreover the integer $A=903080877159491121623$ satisfies $A/2^{40}\le\theta(821378672)$.
--
--   Role: this is segment $122$ of $151$ consecutive segments covering $10^8\le n\le 10^9$, the finite verification behind the range $10^8<t\le10^9$ of Rosser and Schoenfeld's inequality (3.14), $t\,(1-1/(2\log t))<\theta(t)$ (Theorem 4), which is the parent node `TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid_lower`. Since $\theta$ is constant between consecutive integers, the bound at the integers $n$ with $n\le t<n+1$ gives the bound for real $t$, and $20\sqrt t<t/(2\log t)$ holds for $t\ge10^8$. The hypothesis is the lower bound for $\theta$ handed on by the previous segment (for the first segment it follows from `TaoFivePrimes.rosser_schoenfeld_theta_lower_finite_large` at $t=10^8$); the second conjunct is the lower bound this segment hands to the next one. Both conjuncts are unconditional finite statements about the primes up to $821378672$.
--
--   **Formalization Note** The constant $10$ in front of $\sqrt{n+1}$ is a formalization choice: it is weaker than the $2\sqrt{t}$ of Rosser--Schoenfeld's Theorem 19 (which is stated only up to $10^8$) and is all that (3.14) needs on this range. The segment endpoints and the integers $A$, $B$ are the exact values produced by the certificate chain; segment $k$'s $A$ is segment $k+1$'s $B$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois Journal of Mathematics 6 (1962), 64--94, Theorem 4, p. 70, eq. (3.14), https://doi.org/10.1215/ijm/1255631807 (finite verification of the range 10^8 <= t <= 10^9, integer certificate segment 122 of 151; the finite part of the Five Primes node TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid_lower, used in T. Tao, arXiv:1201.6656, Section 9)

import Mathlib.NumberTheory.Chebyshev

namespace TaoFivePrimes

theorem rosser_schoenfeld_theta_lower_mid_lower_cert122
    (hbase : (896343326845943621413 : Real) / 2 ^ 40 <= Chebyshev.theta (815255994 : Real))
    (n : Nat) (h1 : 815255994 <= n) (h2 : n <= 821378671) :
    (((n : Real) + 1) - 10 * Real.sqrt ((n : Real) + 1) <= Chebyshev.theta (n : Real)) /\
      ((903080877159491121623 : Real) / 2 ^ 40 <= Chebyshev.theta (821378672 : Real)) := by sorry

end TaoFivePrimes
