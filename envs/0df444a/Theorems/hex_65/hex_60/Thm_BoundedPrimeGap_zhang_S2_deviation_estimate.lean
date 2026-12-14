-- Prove2me | Theorems.hex_65.hex_60.Thm_BoundedPrimeGap_zhang_S2_deviation_estimate
-- name    : BoundedPrimeGap.zhang_S2_deviation_estimate
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T07:23:59.988602+00:00
-- url     : https://prove2.me/theorems/6560454b-26d8-50f2-9e90-12f49b0dee54
-- title:
--   S2 main-term deviation bound (smooth-modulus level 1/2+1/584)
-- statement:
--   Analytic leaf for the theta-weighted second moment. For the same sieve data and $C>0$, $\kappa_2\ge0$ satisfying $\kappa_2\le\kappa_1\cdot k_0(k_0+2l_0+1)(1+4\varpi)/((2l_0+1)(2l_0+2))$, for all large $x$: $|S_2\theta-c\,M|\le\kappa_2\,(c\,M)$ where $c=\tfrac{722}{181}\cdot\tfrac{k_0}{k_0+2l_0+1}$, $S_2\theta=\sum_{x<n\le2x}\big(\sum_i\theta(n+h_i)\big)\lambda(n)^2$. The decisive input is Theorem 2 (level $1/2+1/584$ distribution for smooth moduli), Zhang's breakthrough; every platform Bombieri-Vinogradov node is only level $1/2-\eta$. Hence Open.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), eqs. (5.2)-(5.6), Theorem 2.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter

namespace BoundedPrimeGap

theorem zhang_S2_deviation_estimate {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (R : ℕ) (lam : (Fin 3500000 → ℕ) → ℝ)
    (C κ2 : ℝ) (hC : 0 < C) (hκ2nonneg : 0 ≤ κ2) :
    ∀ᶠ x : ℕ in atTop,
      |(∑ n ∈ Finset.Ioc x (2 * x),
      (∑ i : Fin 3500000, if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
        (zhangW h R lam n) ^ 2) -
          (((722 : ℝ) / 181) * (3500000 : ℝ) / 3500361) * zhangMainTerm x C|
        ≤ κ2 * ((((722 : ℝ) / 181) * (3500000 : ℝ) / 3500361) *
              zhangMainTerm x C) := by
  sorry

end BoundedPrimeGap
