-- Prove2me | Theorems.hex_8f.hex_2e.Thm_Helfgott_etaStar_core2_MDE_bound_v2_book
-- name    : Helfgott.etaStar_core2_MDE_bound_v2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T22:54:21.561179+00:00
-- url     : https://prove2.me/theorems/8f2e3c5b-8d2a-5cf5-ab0a-982c42290a34
-- title:
--   Base-gap numerical bounds with an explicit upper bound for $K$
-- statement:
--   ## Numerical control of the principal, non-coprime and character-error terms
--
--   Let $y\ge10^{25}$, $1\le q\le3\cdot10^5$, and suppose $y^2\le2^K$ and $K\le3\log y+2$. For $\delta$ satisfying $|\delta|\ge600000/(49q)$, assume the scalar Fourier decay estimate
--   $$\|\widehat\eta(-\delta)\|\le\frac{1.016}{\delta^2}.$$
--   Then, with $M=\widehat\eta(-\delta)y$ and $D=6.2K\log q+1$,
--   $$\frac{\|M\|}{\varphi(q)}\le0.01125\,y,\qquad D\le2\cdot10^{-9}y,\qquad D\ge0,$$
--   and for $E=(10^{-17}+4.7\cdot10^6/\sqrt y)y$,
--   $$E\le(1.4874\cdot10^{-6}+10^{-17})y,\qquad E\ge0.$$
--
--   The upper bound on $K$ is essential: the lower bound $y^2\le2^K$ alone permits arbitrarily large $K$, for which the assertion $D\le2\cdot10^{-9}y$ is false. In the base-gap argument one takes $K=\lceil2\log y/\log2\rceil_++1$, which satisfies the displayed upper bound. The Fourier hypothesis is the numerical consequence of the $31.521$ bound for $\widehat\eta$ and $\pi$ bounds.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean`, proof of `norm_S_etaStar_le_gap`, lines 325–398; corrected by making the canonical upper bound on $K$ explicit.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean norm_S_etaStar_le_gap numerics (lines 325-398); corrected K upper bound

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaStar_core2_MDE_bound_v2_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q K : ℕ} (hq : 1 ≤ q)
    (hqle : (q : ℝ) ≤ 300000) (hK : y ^ 2 ≤ 2 ^ K) {δ : ℝ}
    (hδ : (600000 : ℝ) / (49 * (q : ℝ)) ≤ |δ|)
    (hKupper : (K : ℝ) ≤ 3 * Real.log y + 2)
    (hF : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ)‖ ≤ 1.016 / δ ^ 2) :
    (‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤ 0.01125 * y) ∧
    (6.2 * K * Real.log q + 1 ≤ 2e-9 * y) ∧
    (0 ≤ 6.2 * K * Real.log q + 1) ∧
    ((1e-17 + 4.7e6 / Real.sqrt y) * y ≤ (1.4874e-6 + 1e-17) * y) ∧
    (0 ≤ (1e-17 + 4.7e6 / Real.sqrt y) * y) := by sorry

end Helfgott
