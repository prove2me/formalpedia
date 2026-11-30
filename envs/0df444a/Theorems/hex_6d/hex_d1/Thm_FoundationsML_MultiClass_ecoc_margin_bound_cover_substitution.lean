-- Prove2me | Theorems.hex_6d.hex_d1.Thm_FoundationsML_MultiClass_ecoc_margin_bound_cover_substitution
-- name    : FoundationsML.MultiClass.ecoc_margin_bound_cover_substitution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:39.594139+00:00
-- url     : https://prove2.me/theorems/6dd19f1e-9873-535e-a7fd-4324f58fc327
-- title:
--   Allwein–Schapire–Singer, Theorem 3: substituting the sloppy-cover bound into Eq. (19)
-- statement:
--   This is the substitution step in the proof of Theorem 3 of Allwein, Schapire and Singer (2000), p. 131: "Making the appropriate substitutions, this gives that Eq. (19) is at most (22)". Here the ceilings are kept, and they produce two harmless extra factors.
--
--   **Setting.** Let $\ell\ge2$ be the number of columns of the coding matrix, $d\ge1$ the VC-dimension of the base-classifier space, and $m$ the sample size, with $d\le\ell m$. Let $0<\theta\le1$ and $0<\epsilon\le1$. Theorem 3's proof uses the sloppy-cover bound
--   $$\mathcal N(\mathcal F,2\theta',2\ell e^{-N\theta'^2/2},m')\le\Big(\frac{e\ell m'}{d}\Big)^{dN}\Big\lceil\frac{\ln\ell}{2\theta'^2}\Big\rceil.$$
--   To feed it into the term $2\mathcal N(\mathcal F,\theta/2,\epsilon/8,2m)$ of Eq. (19), one takes $\theta'=\theta/4$ and $m'=2m$, and chooses the number of sampled classifiers
--   $$N=\Big\lceil\frac{32}{\theta^2}\ln\frac{16\ell}{\epsilon}\Big\rceil.$$
--
--   **Statement.**
--   1. The sloppiness is small enough: $2\ell e^{-N(\theta/4)^2/2}\le\epsilon/8$.
--   2. The resulting cover-size term satisfies
--   $$2\Big(\frac{e\ell(2m)}{d}\Big)^{dN}\Big\lceil\frac{\ln\ell}{2(\theta/4)^2}\Big\rceil\le2\cdot\frac{16\ln\ell}{\theta^2}\Big(\frac{2e\ell m}{d}\Big)^{(32d/\theta^2)\ln(16\ell/\epsilon)}\cdot\Big(\frac{2e\ell m}{d}\Big)^{d}.$$
--
--   The right-hand side is the paper's expression (22) without its factor $e^{-m\epsilon^2/32}$, multiplied by $2(2e\ell m/d)^d$. The paper's (22) drops the ceilings in $N$ and in $\lceil 8\ln\ell/\theta^2\rceil$. Restoring them costs the factor $(2e\ell m/d)^d$ and a factor $2$. Both are absorbed by the $O(\cdot)$ in Theorem 3, because the logarithm of $(2e\ell m/d)^d$ is $O(d\log(\ell m/d))$.
--
--   **Formalization Note.** $N$ is a natural number (`Nat.ceil`), the cover-size power is a natural power, and the paper's power with a real exponent is `Real.rpow`. The hypothesis $\epsilon\le1$ makes $\ln(16\ell/\epsilon)\ge0$.
-- source:
--   Allwein, Schapire, Singer, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1 (2000), https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, p. 131, the sloppy-cover bound and the substitution into Eq. (19) giving Eq. (22) (proof of Theorem 3); Eq. (19) is Schapire, Freund, Bartlett, Lee (1998), Theorem 4

import Mathlib

open Real

namespace FoundationsML.MultiClass

theorem ecoc_margin_bound_cover_substitution (ℓ d m : ℕ) (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) (hdm : d ≤ ℓ * m)
    (θ ε : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let N : ℕ := ⌈32 / θ ^ 2 * Real.log (16 * ℓ / ε)⌉₊
    2 * ℓ * Real.exp (-(N * (θ / 4) ^ 2 / 2)) ≤ ε / 8 ∧
      2 * ((Real.exp 1 * ℓ * (2 * m) / d) ^ (d * N) *
          (⌈Real.log ℓ / (2 * (θ / 4) ^ 2)⌉₊ : ℝ)) ≤
        2 * (16 * Real.log ℓ / θ ^ 2 *
          (2 * Real.exp 1 * ℓ * m / d) ^ (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) *
          (2 * Real.exp 1 * ℓ * m / d) ^ d) := by sorry

end FoundationsML.MultiClass
