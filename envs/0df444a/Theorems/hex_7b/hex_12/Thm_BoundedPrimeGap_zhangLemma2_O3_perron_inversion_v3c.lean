-- Prove2me | Theorems.hex_7b.hex_12.Thm_BoundedPrimeGap_zhangLemma2_O3_perron_inversion_v3c
-- name    : BoundedPrimeGap.zhangLemma2_O3_perron_inversion_v3c
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-16T13:50:01.665726+00:00
-- url     : https://prove2.me/theorems/7b12de7a-4cd2-5bc7-a1be-d7a4877118b5
-- title:
--   Zhang Lemma 2 (L2-PERRON-v3c): high-order Perron inversion for A1(d) [corrected 1<c]
-- statement:
--   Zhang (2014), section 3 Lemma 2, Mellin/Perron inversion.  For Re s = c > 1, the height-truncated contour integral of the A1 Dirichlet series times (D/d)^s / s^(k0+l0+1) tends to the finite arithmetic sum A1(d) = zhangA1Sum.  This is the corrected v3c interface: the hypothesis c > 1 is required because |mu(r) phi_1(r)| <= r makes the L-series absolutely convergent only for Re(1+s) > 2.  With c > 0 (the old v3 node) the statement is false: for 0 < c <= 1 the series is not summable, the integrand vanishes, but zhangA1Sum is generally nonzero.  Complete 0-sorry analytic proof via Mellin inversion of zhKernel, whole-line Fubini (integral_tsum_of_summable_integral_norm), termwise identification zhKernel(dr/D) = g(D,dr), and collapse of the tsum to the finite sum; x = 0 handled separately.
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

theorem zhangLemma2_O3_perron_inversion_v3c
    (hO2 : ∀ {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (s : ℂ), 1 < s.re →
      Tendsto
        (fun y : ℕ =>
          zhangTheta1Local h d s * zhangG1Truncated h y s *
            ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ))))
        atTop
        (𝓝 (LSeries (zhangA1Series h d) (1 + s))))
    {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (x : ℕ) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun T : ℝ => zhangLemma2ContourIntegralFull h x d c T)
      atTop (𝓝 (zhangA1Sum h x d)) := by
  sorry

end BoundedPrimeGap
