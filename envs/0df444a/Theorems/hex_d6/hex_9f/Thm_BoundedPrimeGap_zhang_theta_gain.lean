-- Prove2me | Theorems.hex_d6.hex_9f.Thm_BoundedPrimeGap_zhang_theta_gain
-- name    : BoundedPrimeGap.zhang_theta_gain
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T07:25:28.201657+00:00
-- url     : https://prove2.me/theorems/d69f722d-eb06-5c26-8157-02601dbe420e
-- title:
--   Theta-weighted second moment exceeds log(3x) times first moment
-- statement:
--   For an admissible $k_0$-tuple and large $x$ there are weights $\lambda$ with $\log(3x)\sum_{x<n\le2x}\lambda(n)^2<\sum_{x<n\le2x}(\sum_i\theta(n+h_i))\lambda(n)^2$, i.e. $S_2-\log(3x)S_1>0$. Reduces to the paired main-term estimates plus the positivity of $\omega$.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), eq. (2.3), §5.7-§5.8.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter

namespace BoundedPrimeGap

theorem zhang_theta_gain {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
        Real.log (3 * (x : ℝ)) *
            (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2)
          <
        (∑ n ∈ Finset.Ioc x (2 * x),
          (∑ i : Fin 3500000,
            if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
              (zhangW h R lam n) ^ 2) := by
  sorry

end BoundedPrimeGap
