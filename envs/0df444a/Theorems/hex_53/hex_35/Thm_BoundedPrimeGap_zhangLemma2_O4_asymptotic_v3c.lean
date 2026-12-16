-- Prove2me | Theorems.hex_53.hex_35.Thm_BoundedPrimeGap_zhangLemma2_O4_asymptotic_v3c
-- name    : BoundedPrimeGap.zhangLemma2_O4_asymptotic_v3c
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-16T13:52:15.088097+00:00
-- url     : https://prove2.me/theorems/5335fdcb-4b47-5624-88bb-3f4d53fdd25b
-- title:
--   Zhang Lemma 2 (3.3) v3c: asymptotic of A1(d) by contour shift [corrected 1<c]
-- statement:
--   Zhang (2014), section 3 Lemma 2, equation (3.3).  Given the corrected Perron inversion (hO3 with c > 1), A1(d) has the main term (theta_1(d)/l0!)(log(D/d))^l0 plus an O(L^(l0-1+eps)) error, L = log x.  The proof moves the contour from sigma = 1/L to sigma = -kappa(log D0)^{-1} using the zero-free region of zeta and Cauchy's formula at s = 0.  This interface keeps hO3 as an explicit argument; the contour-shift/section-3 analytic content remains an Open leaf (Mathlib has no residue API).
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

theorem zhangLemma2_O4_asymptotic_v3c
    (hO3 : ∀ {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (x : ℕ) (c : ℝ), 1 < c →
      Tendsto (fun T : ℝ => zhangLemma2ContourIntegralFull h x d c T)
        atTop (𝓝 (zhangA1Sum h x d)))
    {k : ℕ} (h : Fin k → ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, d ≠ 0 → (d : ℝ) < zhangD x →
      ‖zhangA1Sum h x d -
        (zhangTheta1Local h d 0 / (Nat.factorial zhangL0 : ℂ)) *
          (Real.log (zhangD x / (d : ℝ)) : ℂ) ^ zhangL0‖
      ≤ C * (Real.log (x : ℝ)) ^ zhangL0 := by
  sorry

end BoundedPrimeGap
