-- Prove2me | Theorems.hex_ab.hex_37.Thm_BoundedPrimeGap_zhang_S1_upper_bound
-- name    : BoundedPrimeGap.zhang_S1_upper_bound
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T07:24:37.059032+00:00
-- url     : https://prove2.me/theorems/ab375635-5e26-59f1-b55b-d71b864f9198
-- title:
--   S1 upper bound (4.20)
-- statement:
--   For an admissible $k_0$-tuple, there are sieve data with $\kappa_1<e^{-1200}$ such that $\log(3x)\,\sum_{x<n\le2x}\lambda(n)^2\le\tfrac{1168}{293}(1+\kappa_1)M$ eventually. A direct reduction to the S1 deviation leaf via $|A-cM|\le\kappa_1 cM$.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), eq. (4.20).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter

namespace BoundedPrimeGap

theorem zhang_S1_upper_bound {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
    ∃ C : ℝ, 0 < C ∧
    ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
    ∃ κ2 : ℝ, 0 ≤ κ2 ∧ κ2 ≤ zhangKappa2Bound κ1 ∧
    ∀ᶠ x : ℕ in atTop,
      Real.log (3 * (x : ℝ)) *
          (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2)
        ≤ (1168 : ℝ) / 293 * (1 + κ1) * zhangMainTerm x C := by
  sorry

end BoundedPrimeGap
