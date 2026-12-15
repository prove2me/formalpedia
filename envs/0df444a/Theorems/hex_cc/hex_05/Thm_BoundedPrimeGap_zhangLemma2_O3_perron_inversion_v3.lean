-- Prove2me | Theorems.hex_cc.hex_05.Thm_BoundedPrimeGap_zhangLemma2_O3_perron_inversion_v3
-- name    : BoundedPrimeGap.zhangLemma2_O3_perron_inversion_v3
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-15T03:37:29.72366+00:00
-- url     : https://prove2.me/theorems/cc059d5e-afd5-56e8-8777-8b3c9440bf37
-- title:
--   Zhang Lemma 2 (L2-PERRON-v3): high-order Perron inversion for A1(d)
-- statement:
--   Zhang (2014), section 3 Lemma 2, Mellin/Perron inversion.  For
--   $\operatorname{Re}s=c>0$,
--   $$
--   \sum_{(r,d)=1}\frac{\mu(r)\varphi_1(r)}{r}g(dr)
--   =\frac{1}{2\pi i}\int_{(c)}\frac{\vartheta_1(d,s)G_1(s)}{\zeta(1+s)^{k_0}}
--    \frac{(D/d)^s}{s^{k_0+l_0+1}}\,ds .
--   $$
--   The left side is the finite arithmetic sum A1(d) (the definition
--   `zhangA1Sum`), and the right side is the height-truncated contour limit.
--   The proved Dirichlet-series identity (O2) is an explicit argument, since the
--   finite Euler product must be replaced by the Dirichlet series before inversion.
--
--   This repairs the disproved O3: the old statement equated the single-$d$
--   contour with $\log(3x)\sum w(n)^2$, which depends on the sieve weights
--   $\lambda,R$ absent from the contour; taking $\lambda=0,1$ gave a contradiction.
--   Here both sides are independent of $\lambda,R$ and involve only $A_1(d)$.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3
open Filter
open Topology
open Complex

namespace BoundedPrimeGap

theorem zhangLemma2_O3_perron_inversion_v3
    (hO2 : ∀ {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (s : ℂ), 1 < s.re →
      Tendsto
        (fun y : ℕ =>
          zhangTheta1Local h d s * zhangG1Truncated h y s *
            ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ))))
        atTop
        (𝓝 (LSeries (zhangA1Series h d) (1 + s))))
    {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (x : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun T : ℝ => zhangLemma2ContourIntegralFull h x d c T)
      atTop (𝓝 (zhangA1Sum h x d)) := by
  sorry

end BoundedPrimeGap
