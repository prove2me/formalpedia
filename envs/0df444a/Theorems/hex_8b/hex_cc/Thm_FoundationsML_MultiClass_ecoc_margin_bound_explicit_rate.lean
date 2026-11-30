-- Prove2me | Theorems.hex_8b.hex_cc.Thm_FoundationsML_MultiClass_ecoc_margin_bound_explicit_rate
-- name    : FoundationsML.MultiClass.ecoc_margin_bound_explicit_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:25:29.763047+00:00
-- url     : https://prove2.me/theorems/8bcc1d8f-1ad6-4bd4-b752-9f30a28b21fd
-- title:
--   Allwein–Schapire–Singer, Theorem 3: explicit constant in the $O(\cdot)$ rate
-- statement:
--   This makes explicit the $O(\cdot)$ term in Theorem 3 of Allwein, Schapire and Singer (2000), p. 127. It bounds the value of $\epsilon$ chosen at the end of the proof (p. 131) by the rate stated in the theorem, with the explicit constant $70$.
--
--   **Setting.** Let $\ell\ge2$ be the number of columns of the coding matrix and $d\ge1$ the VC-dimension of the base-classifier space. Let $m$ be the sample size, with the paper's standing assumption $m\ge d\ell$. Let $0<\theta\le1$ and $0<\delta<1$. The proof of Theorem 3 sets
--   $$\epsilon=16\left(\frac{\ln\!\big(\frac{16\ln\ell}{\delta\theta^2}\big)}{8m}+\frac{2d}{m\theta^2}\ln\Big(\frac{2e\ell m}{d}\Big)\ln\Big(\frac{e\ell^2m}{d}\Big)\right)^{1/2}.$$
--
--   **Statement.**
--   $$\epsilon\le\frac{70}{\sqrt m}\left(\frac{d\ln^2(\ell m/d)}{\theta^2}+\ln\frac1\delta\right)^{1/2}.$$
--
--   Together with the fact that this $\epsilon$ makes the failure probability (22) at most $\delta$, this gives the generalization bound of Theorem 3 with an explicit constant:
--   $$\Pr_{\mathcal D}[\mathcal M_{f,\eta}\le0]\le\Pr_S[\mathcal M_{f,\eta}\le\theta]+\frac{70}{\sqrt m}\Big(\frac{d\log^2(\ell m/d)}{\theta^2}+\log\frac1\delta\Big)^{1/2}.$$
--
--   **Formalization Note.** The logarithms are natural logarithms. The hypothesis $\theta\le1$ reflects that margins lie in $[-1,1]$.
-- source:
--   Allwein, Schapire, Singer, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1 (2000), https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, p. 127 Theorem 3 (rate O(m^{-1/2}(d log^2(lm/d)/theta^2 + log(1/delta))^{1/2})) and p. 131 (choice of epsilon)

import Mathlib

open Real

namespace FoundationsML.MultiClass

theorem ecoc_margin_bound_explicit_rate (ℓ d m : ℕ) (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) (hdm : d * ℓ ≤ m)
    (θ δ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    16 * Real.sqrt (Real.log (16 * Real.log ℓ / (δ * θ ^ 2)) / (8 * m) +
        2 * d / (m * θ ^ 2) * Real.log (2 * Real.exp 1 * ℓ * m / d) *
          Real.log (Real.exp 1 * ℓ ^ 2 * m / d)) ≤
      70 / Real.sqrt m *
        Real.sqrt (d * Real.log (ℓ * m / d) ^ 2 / θ ^ 2 + Real.log (1 / δ)) := by sorry

end FoundationsML.MultiClass
