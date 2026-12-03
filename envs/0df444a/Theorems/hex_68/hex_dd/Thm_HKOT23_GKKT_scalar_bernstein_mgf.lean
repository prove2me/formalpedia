-- Prove2me | Theorems.hex_68.hex_dd.Thm_HKOT23_GKKT_scalar_bernstein_mgf
-- name    : HKOT23.GKKT.scalar_bernstein_mgf
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:29.180924+00:00
-- url     : https://prove2.me/theorems/68dd814d-ea9d-55d1-b2e0-4e7d8af407d0
-- title:
--   A scalar Bernstein moment condition bounds the MGF
-- statement:
--   Let $(\Omega,\mu)$ be a probability space and let $Y:\Omega\to\mathbb R$ be measurable with $\int Y\,d\mu=0$. Assume that for every integer $p\ge2$,
--   $$\int |Y|^p\,d\mu\le27\,6^{p-2}p!.$$
--   For any $t\in\mathbb R$ with $6|t|<1$ and integrable $e^{|tY|}$,
--   $$\int e^{tY}\,d\mu\le\exp\left(\frac{27t^2}{1-6|t|}\right).$$
--
--   This is the moment-to-MGF estimate used for the scalar concentration theorem.
-- source:
--   Local Lean source: `Solutions/HKOT23ScalarMGF.lean`, lines 56–85 (module `Solutions.HKOT23ScalarMGF`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
import Theorems.hex_61.hex_e5.Thm_HKOT23_GKKT_bernstein_series_term_bound
import Theorems.hex_f4.hex_29.Thm_HKOT23_GKKT_hasSum_integral_exp
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.scalar_bernstein_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (hmean : (∫ ω, Y ω ∂μ)=0)
    (hm : ∀ p : ℕ, 2 ≤ p → (∫ ω, |Y ω|^p ∂μ) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ))
    (t : ℝ) (ht : 6*|t| < 1)
    (he : Integrable (fun ω => Real.exp |t*Y ω|) μ) :
    (∫ ω, Real.exp (t*Y ω) ∂μ) ≤ Real.exp (27*t^2/(1-6*|t|)) := by sorry
