-- Prove2me | Theorems.hex_64.hex_8a.Thm_InfoRelaxTS_Gap_lemma_6_two_sided
-- name    : InfoRelaxTS.Gap.lemma_6_two_sided
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:14:54.217837+00:00
-- url     : https://prove2.me/theorems/648a9b73-4878-5f55-a6ba-d66c80543fa3
-- title:
--   Lemma 6 (conditional, two-sided): maximal tail of the posterior-mean path
-- statement:
--   This is Lemma 6 of Min, Maglaras and Moallemi (maximal sub-Gaussian tail of the posterior-mean path), in the conditional and two-sided form in which it is applied in the proof of Theorem 3, eq. (280).
--
--   Consider $K$ arms with natural-exponential-family rewards with $L$-smooth log-partition functions and conjugate priors. Let $y=(y_b)_{b}$ be any belief state in which every arm has a proper conjugate prior $y_b=(\xi_b,\nu_b)$, and let $\mathcal I(y)$ be the joint law of the mean rewards and reward sequences under this belief. For an arm $a$ write $\bar\mu_a$ for its prior mean and $\hat\mu_{a,i}$ for its posterior-predictive mean after observing $i$ rewards of arm $a$. Put
--
--   $$
--   \sigma_n=\sqrt{\frac{L\,n}{\nu_a(\nu_a+n)}} .
--   $$
--
--   Then for every sign $s\in\{+1,-1\}$ (formally, every real $s$ with $s^2=1$) and every $z>0$,
--
--   $$
--   \mathbb E_{\mathcal I(y)}\Big[\Big(\max_{0\le i\le n} s\,\hat\mu_{a,i}-\big(s\,\bar\mu_a+z\sigma_n\big)\Big)^{+}\Big]\le\frac{\sigma_n}{z}\,e^{-z^2/2}.
--   $$
--
--   For $s=+1$ and a common prior pseudo-count this is exactly Lemma 6, eq. (234). Allowing an arbitrary proper belief $y$ gives the statement conditional on $\mathcal F_{t-1}$ with $\sigma_n=\Delta_t^\pi(a,n)$, which is how Lemma 6 is invoked in (280). The case $s=-1$ is the matching bound for the running minimum of the posterior-mean path, $\mathbb E[(\bar\mu_a-z\sigma_n-\min_{i\le n}\hat\mu_{a,i})^+]$, because $\{-\hat\mu_{a,i}\}$ is also a martingale with $\sigma_n$-sub-Gaussian terminal value.
--
--   **Formalization Note** The running maximum is written as `Finset.sup'` over `range (n+1)`; `muHat M y a i ω` is the posterior-predictive mean of arm `a` after `i` of its rewards, and `I M y` is the joint law of outcomes under belief `y`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.4.3, Lemma 6, eq. (234)-(236); conditional use in eq. (280)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem lemma_6_two_sided {K : ℕ} (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ)
    (s : ℝ) (hs : s ^ 2 = 1) :
    ∀ z : ℝ, 0 < z →
      ∫ ω, max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun i => s * muHat M y a i ω)
          - (s * muBar M a (y a) + z * Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))))) 0 ∂(I M y)
      ≤ Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))) / z * Real.exp (-z ^ 2 / 2) := by sorry

end InfoRelaxTS.Gap
