-- Prove2me | Theorems.hex_bb.hex_ec.Thm_Helfgott_norm_fourier_etaU_le_first_book
-- name    : Helfgott.norm_fourier_etaU_le_first_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T23:40:56.464552+00:00
-- url     : https://prove2.me/theorems/bbec8764-c8a7-561c-9809-430cb00f2c8f
-- title:
--   First-order Fourier decay for etaU: $\|\hat\eta(t)\|\le1/|t|$
-- statement:
--   ### First-order Fourier decay of the logarithmic smoothing
--
--   For every nonzero real frequency $t$, the Fourier transform of
--   $$\eta(u)=\int_0^\infty \eta_2(u/w)\,\varphi(w)\,\frac{dw}{w}$$
--   satisfies
--   $$\left\|\widehat\eta(t)\right\|\le \frac1{|t|}.$$
--
--   The proof uses the first-order cancellation estimate for $\eta_2$, the change of variables $u=wv$, Fubini's theorem, and $\int_0^\infty we^{-w^2/2}\,dw=1$. Since $8\log2<2\pi$, the constant $8\log2/(2\pi)$ is absorbed into $1$.
--
--   This is a first-order alternative to the sharper second-order bound in `norm_fourier_etaU_le_book`; it is sufficient in the base gap because $|\delta|\ge600000/(49q)$ and $q/\varphi(q)$ is bounded by an explicit small constant.
--
--   Source: Helfgott, *The ternary Goldbach conjecture*, Appendix B.6; first-order variation estimate also formalized in TaoFivePrimes.eta0_fourier_decay_variation_source.
-- source:
--   Helfgott ternary Goldbach smoothing estimates; TaoFivePrimes.eta0_fourier_decay_variation_source

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem norm_fourier_etaU_le_first_book {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (fun u => (etaU u : ℂ)) t‖ ≤ 1 / |t| := by sorry

end Helfgott
