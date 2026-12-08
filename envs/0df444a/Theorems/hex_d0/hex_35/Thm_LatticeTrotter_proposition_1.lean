-- Prove2me | Theorems.hex_d0.hex_35.Thm_LatticeTrotter_proposition_1
-- name    : LatticeTrotter.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:16.217924+00:00
-- url     : https://prove2.me/theorems/d0354a82-0b72-51a0-9f43-0ba2a358fa1a
-- title:
--   Proposition 1: $\frac{d}{dt}\mathrm{Ad}_{e^{tX}}(Y(t))=\mathrm{Ad}_{e^{tX}}(\mathrm{ad}_X(Y(t)))+\mathrm{Ad}_{e^{tX}}(Y'(t))$
-- statement:
--   Let $X$ be an operator and $Y(t)$ an infinitely differentiable operator-valued function. Then for every real $t$ the map $t\mapsto\mathrm{Ad}_{e^{tX}}(Y(t))=e^{tX}Y(t)e^{-tX}$ is differentiable at $t$ with derivative
--   $$\frac{d}{dt}\big[\mathrm{Ad}_{e^{tX}}(Y(t))\big]=\mathrm{Ad}_{e^{tX}}(\mathrm{ad}_X(Y(t)))+\mathrm{Ad}_{e^{tX}}(Y'(t)).$$
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
--   - encoding: d/dt[Ad_{e^{tX}}(Y(t))] = … (Eq. (40)) → HasDerivAt (s ↦ AdExp X s (Y s)) (…) t for every real t; reason: the identity of derivatives together with the differentiability it presupposes
-- source:
--   arXiv:1901.00564v2, Proposition 1, Supplementary Material p. S7 (PDF 14)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Proposition 1 (differentiation rule; arXiv:1901.00564v2, Supplementary Material p. S7,
PDF 14), Eq. (40): `d/dt Ad_{e^{tX}}(Y(t)) = Ad_{e^{tX}}(ad_X(Y(t))) + Ad_{e^{tX}}(Y'(t))`. -/
theorem proposition_1 {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (Y : ℝ → Matrix ι ι ℂ) (hY : ContDiff ℝ ∞ Y) (t : ℝ) :
    HasDerivAt (fun s : ℝ => AdExp X s (Y s))
      (AdExp X t (ad X (Y t)) + AdExp X t (deriv Y t)) t := by sorry

end LatticeTrotter
