-- Prove2me | Theorems.hex_53.hex_0e.Thm_LatticeTrotter_corollary_1
-- name    : LatticeTrotter.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:18.235676+00:00
-- url     : https://prove2.me/theorems/530ebb7a-9531-5f71-9540-043f1c9738bb
-- title:
--   Corollary 1: $\frac{d^p}{dt^p}\mathrm{Ad}_{e^{tX}}(Y(t))=\sum_{j=0}^p\binom pj\mathrm{Ad}_{e^{tX}}\mathrm{ad}_X^j(Y^{(p-j)}(t))$
-- statement:
--   Let $p$ be a positive integer, $X$ an operator and $Y(t)$ an infinitely differentiable operator-valued function. Then for every real $t$
--   $$\frac{d^p}{dt^p}\big[\mathrm{Ad}_{e^{tX}}(Y(t))\big]=\sum_{j=0}^p\binom pj\mathrm{Ad}_{e^{tX}}\mathrm{ad}_X^j\big(Y^{(p-j)}(t)\big).$$
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Corollary 1, Supplementary Material p. S7 (PDF 14)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Corollary 1 (higher-order differentiation rule; arXiv:1901.00564v2, Supplementary
Material p. S7, PDF 14), Eq. (41): for every positive integer `p`,
`d^p/dt^p Ad_{e^{tX}}(Y(t)) = Σ_{j=0}^{p} (p choose j) Ad_{e^{tX}} ad_X^j (Y^{(p−j)}(t))`. -/
theorem corollary_1 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) (hp : 1 ≤ p)
    (X : Matrix ι ι ℂ) (Y : ℝ → Matrix ι ι ℂ) (hY : ContDiff ℝ ∞ Y) (t : ℝ) :
    iteratedDeriv p (fun s : ℝ => AdExp X s (Y s)) t =
      ∑ j ∈ Finset.range (p + 1),
        ((p.choose j : ℕ) : ℂ) • AdExp X t ((ad X)^[j] (iteratedDeriv (p - j) Y t)) := by sorry

end LatticeTrotter
