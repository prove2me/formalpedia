-- Prove2me | Theorems.hex_61.hex_e5.Thm_HKOT23_GKKT_bernstein_series_term_bound
-- name    : HKOT23.GKKT.bernstein_series_term_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:53:00.986335+00:00
-- url     : https://prove2.me/theorems/61e5a37d-4de0-50e6-b264-f1607ce807e0
-- title:
--   A bound for each higher exponential-series term
-- statement:
--   Let $\mu$ be a measure on a measurable space, let $Y$ be real-valued, let $t\in\mathbb R$, and let $k\in\mathbb N$. If
--   $$\int|Y|^{k+2}\,d\mu\le27\,6^k(k+2)!,$$
--   then
--   $$\int\frac{(tY)^{k+2}}{(k+2)!}\,d\mu\le27t^2(6|t|)^k.$$
--   The integrals are the formalized real Bochner integrals.
--
--   This is the coefficient estimate used to bound the moment-generating function in the scalar Bernstein argument.
-- source:
--   Local proved source: [Solutions/HKOT23ScalarMGF.lean, lines 27–54](/home/krivi/internship/lean/Solutions/HKOT23ScalarMGF.lean:27) (source module Solutions.HKOT23ScalarMGF). Local exponential-series coefficient estimate for the scalar Bernstein argument in GKKT20 Theorem 6; Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.bernstein_series_term_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (t : ℝ) (k : ℕ)
    (hm : (∫ ω, |Y ω|^(k+2) ∂μ) ≤
      27*(6:ℝ)^k*((k+2).factorial:ℝ)) :
    (∫ ω, (t*Y ω)^(k+2)/((k+2).factorial:ℝ) ∂μ) ≤
      27*t^2*(6*|t|)^k := by sorry
