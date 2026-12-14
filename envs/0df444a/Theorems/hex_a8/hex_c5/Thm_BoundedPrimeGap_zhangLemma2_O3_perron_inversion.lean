-- Prove2me | Theorems.hex_a8.hex_c5.Thm_BoundedPrimeGap_zhangLemma2_O3_perron_inversion
-- name    : BoundedPrimeGap.zhangLemma2_O3_perron_inversion
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T10:41:44.891192+00:00
-- url     : https://prove2.me/theorems/a8c554b3-c077-527f-872c-4c2bc1bd398e
-- title:
--   Zhang Lemma 2 (L2-INT): high-order Perron inversion
-- statement:
--   Zhang (2014), §3 Lemma 2, equation (L2-INT). Let $A_1(d,s)=\sum_{(r,d)=1}\mu(r)\varphi_1(r)r^{-1-s}$. The Mellin/Perron inversion of the kernel $s^{-(k_0+l_0+1)}$ identifies the first sieve moment with the limit of the contour integral
--   $$
--   \lim_{T\to\infty}\frac1{2\pi}\int_{-T}^{T}
--   A_1(d,1+c+it)\left(\frac{D}{d}\right)^{c+it}\frac{dt}{(c+it)^{k_0+l_0+1}}
--   =\log(3x)\sum_{x<n\le 2x}\lambda(n)^2.
--   $$
--   The statement takes the proved Dirichlet-series identity (O2) as an explicit argument, because the finite Euler product must be replaced by the Dirichlet series before inversion. This is the order-$(k_0+l_0+1)$ analogue of the platform's order-one Perron truncation theorem.
--
--   Matches Zhang (2014), §3 Lemma 2, (L2-INT).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangLemma2_O3_perron_inversion
    (hO2 : ∀ {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (s : ℂ), 1 < s.re →
      Tendsto
        (fun y : ℕ =>
          zhangTheta1Local h d s * zhangG1Truncated h y s *
            ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ))))
        atTop
        (𝓝 (LSeries (zhangA1Series h d) (1 + s))))
    {k : ℕ} (h : Fin k → ℕ) (R : ℕ) (lam : (Fin k → ℕ) → ℝ) (x : ℕ) :
    Filter.limUnder atTop (fun T : ℝ =>
      (zhangLemma2ContourIntegralFull h x 1 (1 : ℝ) T).re) =
      Real.log (3 * (x : ℝ)) *
        (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2) := by
  sorry

end BoundedPrimeGap
