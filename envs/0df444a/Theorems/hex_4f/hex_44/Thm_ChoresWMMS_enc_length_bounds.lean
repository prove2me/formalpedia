-- Prove2me | Theorems.hex_4f.hex_44.Thm_ChoresWMMS_enc_length_bounds
-- name    : ChoresWMMS.enc_length_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:11:09.733145+00:00
-- url     : https://prove2.me/theorems/4f44c004-9789-5fb7-89ad-34e5e32b5789
-- title:
--   $|\langle a\rangle|=2\,\mathrm{size}(a)+1$ and $|\langle pq\rangle|\le|\langle p\rangle|+|\langle q\rangle|$
-- statement:
--   Exact lengths of the number codes used in Theorem 2, and subadditivity of the rational code under multiplication.
--
--   Write $\mathrm{size}(a)$ for the number of binary digits of $a\in\mathbb N$ ($\mathrm{size}(0)=0$), and $\langle\cdot\rangle$ for the codes `encNat`, `encRat`.
--
--   1. For every $a\in\mathbb N$: $|\langle a\rangle|=2\,\mathrm{size}(a)+1$.
--   2. For every $q\in\mathbb Q$ in lowest terms $q=\pm\frac{n}{d}$: $|\langle q\rangle|=2\big(\mathrm{size}(n)+\mathrm{size}(d)\big)+3$.
--   3. For all $p,q\in\mathbb Q$:
--   $$
--   |\langle p\,q\rangle|\ \le\ |\langle p\rangle|+|\langle q\rangle| .
--   $$
--
--   In the algorithm of Theorem 2 (Appendix A.2), the LP thresholds are products $\min(\alpha,c)\,\mu_i$ of input-derived rationals. Part 3 shows their codes are no longer than the sum of the factors' codes. So the intermediate strings of the algorithm stay of polynomial length, which is a prerequisite for the polynomial running time of `threshold_scale_polytime`.
-- source:
--   arXiv:2510.06581v2, Theorem 2 (p. 8) and Appendix A.2 (pp. 29-30): polynomial-time specification of the LP thresholds; encoding fixed in the platform definition ChoresWMMS_Complexity.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem enc_length_bounds :
    (∀ a : ℕ, (encNat a).length = 2 * Nat.size a + 1) ∧
    (∀ q : ℚ, (encRat q).length = 2 * (Nat.size q.num.natAbs + Nat.size q.den) + 3) ∧
    (∀ p q : ℚ, (encRat (p * q)).length ≤ (encRat p).length + (encRat q).length) := by sorry

end ChoresWMMS
