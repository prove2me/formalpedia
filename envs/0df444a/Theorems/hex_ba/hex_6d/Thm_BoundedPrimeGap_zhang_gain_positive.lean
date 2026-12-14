-- Prove2me | Theorems.hex_ba.hex_6d.Thm_BoundedPrimeGap_zhang_gain_positive
-- name    : BoundedPrimeGap.zhang_gain_positive
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-14T07:24:12.523175+00:00
-- url     : https://prove2.me/theorems/ba6dfddb-6ca5-5555-bc76-8b7f3805cea8
-- title:
--   Positivity of the omega coefficient
-- statement:
--   Pure numerical lemma. If $\kappa_1<e^{-1200}$ and $\kappa_2\le\kappa_1\cdot k_0(k_0+2l_0+1)(1+4\varpi)/((2l_0+1)(2l_0+2))$, then $\tfrac{722}{181}\tfrac{k_0}{k_0+2l_0+1}(1-\kappa_2)-\tfrac{1168}{293}(1+\kappa_1)>0$. Proved from $e^{-1200}<10^{-100}$ and the explicit constant ratio $<10^8$; no analytic input.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), §5.8.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib

namespace BoundedPrimeGap

theorem zhang_gain_positive (κ1 κ2 : ℝ)
    (hκ1 : κ1 < Real.exp (-1200))
    (hκ2 : κ2 ≤ κ1 * ((3500000:ℝ) * 3500361 * (293/292) / (361*362))) :
    0 < (722:ℝ)/181 * (3500000:ℝ)/3500361 * (1 - κ2)
        - (1168:ℝ)/293 * (1 + κ1) := by
  sorry

end BoundedPrimeGap
