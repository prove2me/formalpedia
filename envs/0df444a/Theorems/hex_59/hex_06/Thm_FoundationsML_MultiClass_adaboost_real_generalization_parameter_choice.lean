-- Prove2me | Theorems.hex_59.hex_06.Thm_FoundationsML_MultiClass_adaboost_real_generalization_parameter_choice
-- name    : FoundationsML.MultiClass.adaboost_real_generalization_parameter_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:52:24.813518+00:00
-- url     : https://prove2.me/theorems/59065e03-72ce-571a-8bea-faf947fd03ed
-- title:
--   Choice of $\varepsilon$ in Eq. (B.5) makes the bound (B.4) at most $\delta$ (Schapire–Singer, App. B)
-- statement:
--   This is the parameter calculation (Eqs. (B.4)–(B.5)) in the proof of Theorem 8 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999, Appendix B. It shows that the chosen deviation $\varepsilon$ makes the failure probability of the generalization-error bound at most $\delta$.
--
--   **Setting.** Let $m$ and $d$ be integers with $1\le d\le m$ (sample size and pseudodimension), let $0<\theta\le1$ be a margin and $0<\delta\le1$ a confidence parameter. Define (Eq. (B.5))
--   $$
--   \varepsilon=16\left(\frac{\ln(2/\delta)}{8m}+\frac{2d}{m\theta^2}\ln\Big(\frac{8em}{d}\Big)\ln\Big(\frac{em}{d}\Big)\right)^{1/2}.
--   $$
--
--   **Statement.** With $N=(32/\theta^2)\ln(16/\varepsilon)$, the quantity (B.4) is at most $\delta$:
--   $$
--   2\left(\frac{8em}{\theta d}\right)^{(32d/\theta^2)\ln(16/\varepsilon)}e^{-\varepsilon^2m/32}\le\delta.
--   $$
--
--   In the proof of Theorem 8, the left side bounds the probability that some weighted average $f$ in the convex hull of the weak hypotheses has $\Pr_{\mathcal D}[yf(x)\le0]>\Pr_S[yf(x)\le\theta]+\varepsilon$. It combines the sloppy-cover estimate $\mathcal N(\mathrm{co}(\mathcal H),\theta/2,\varepsilon/8,2m)\le(8em/(\theta d))^{dN}$ with Eq. (B.1). The statement is therefore the step that turns that tail bound into the explicit $O\big(m^{-1/2}(d\log^2(m/d)/\theta^2+\log(1/\delta))^{1/2}\big)$ rate of Theorem 8.
--
--   **Formalization Note.** As in the source, the exponent $N$ is a real number, so the power is a real power (`Real.rpow`).
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 39-40, Appendix B, proof of Theorem 8, Eqs. (B.4)-(B.5) and the following logarithm computation

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_real_generalization_parameter_choice (m d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ε : ℝ := 16 * Real.sqrt (Real.log (2 / δ) / (8 * m) +
      2 * d / (m * θ ^ 2) * Real.log (8 * Real.exp 1 * m / d) * Real.log (Real.exp 1 * m / d))
    2 * (8 * Real.exp 1 * m / (θ * d)) ^ (32 * d / θ ^ 2 * Real.log (16 / ε)) *
      Real.exp (-(ε ^ 2 * m / 32)) ≤ δ := by sorry

end FoundationsML.MultiClass
