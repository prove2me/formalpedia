-- Prove2me | Theorems.hex_73.hex_83.Thm_FoundationsML_MultiClass_ecoc_margin_bound_parameter_choice
-- name    : FoundationsML.MultiClass.ecoc_margin_bound_parameter_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:18:30.983644+00:00
-- url     : https://prove2.me/theorems/7383afb5-712a-5edd-9bc9-ad07a570bd8d
-- title:
--   Allwein–Schapire–Singer, Theorem 3: choice of $\epsilon$ in Eq. (22)
-- statement:
--   This is the final parameter computation in the proof of Theorem 3 of Allwein, Schapire and Singer (2000), p. 131, Eq. (22) and the choice of $\epsilon$ that follows it.
--
--   **Setting.** Let $\ell\ge2$ be the number of columns of the coding matrix, $d\ge1$ the VC-dimension of the base-classifier space, and $m$ the sample size, with $d\le\ell m$ (implied by the paper's standing assumption $m\ge d\ell$). Let $0<\theta\le1$ be the margin parameter and $0<\delta<1$ the confidence parameter. Define
--   $$\epsilon=16\left(\frac{\ln\!\big(\frac{16\ln\ell}{\delta\theta^2}\big)}{8m}+\frac{2d}{m\theta^2}\ln\Big(\frac{2e\ell m}{d}\Big)\ln\Big(\frac{e\ell^2m}{d}\Big)\right)^{1/2}.$$
--
--   **Statement.**
--   1. $\epsilon\ge16\sqrt{d/(me)}$;
--   2. the probability bound of Eq. (22) is at most $\delta$:
--   $$\frac{16\ln\ell}{\theta^2}\Big(\frac{2e\ell m}{d}\Big)^{(32d/\theta^2)\ln(16\ell/\epsilon)}e^{-m\epsilon^2/32}\le\delta.$$
--
--   In the paper, Eq. (22) is the bound on the failure probability $2\mathcal N(\mathcal F,\theta/2,\epsilon/8,2m)e^{-\epsilon^2m/32}$ of Schapire et al.'s sloppy-cover theorem (Eq. (19)), after inserting the sloppy-cover bound $\mathcal N(\mathcal F,2\theta,2\ell e^{-N\theta^2/2},m)\le(e\ell m/d)^{dN}\lceil\ln\ell/(2\theta^2)\rceil$. This lemma shows that the stated choice of $\epsilon$, which is of order $\frac1{\sqrt m}\big(\frac{d\log^2(\ell m/d)}{\theta^2}+\log\frac1\delta\big)^{1/2}$, makes the failure probability at most $\delta$. That yields the rate in Theorem 3.
--
--   **Formalization Note.** The hypothesis $\theta\le1$ (margins lie in $[-1,1]$) is what makes the quantity under the square root at least $2d/(m\theta^2)\ge d/(me)$, as the paper asserts. The power is a real power (`Real.rpow`) with base $2e\ell m/d>1$.
-- source:
--   Allwein, Schapire, Singer, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1 (2000), https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, p. 131, Eq. (22) and the following choice of epsilon (proof of Theorem 3)

import Mathlib

open Real

namespace FoundationsML.MultiClass

theorem ecoc_margin_bound_parameter_choice (ℓ d m : ℕ) (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) (hdm : d ≤ ℓ * m)
    (θ δ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let ε : ℝ := 16 * Real.sqrt (Real.log (16 * Real.log ℓ / (δ * θ ^ 2)) / (8 * m) +
        2 * d / (m * θ ^ 2) * Real.log (2 * Real.exp 1 * ℓ * m / d) *
          Real.log (Real.exp 1 * ℓ ^ 2 * m / d))
    16 * Real.sqrt (d / (m * Real.exp 1)) ≤ ε ∧
      16 * Real.log ℓ / θ ^ 2 *
          (2 * Real.exp 1 * ℓ * m / d) ^ (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) *
          Real.exp (-(m * ε ^ 2) / 32) ≤ δ := by sorry

end FoundationsML.MultiClass
