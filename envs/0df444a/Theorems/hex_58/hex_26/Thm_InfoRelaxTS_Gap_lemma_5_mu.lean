-- Prove2me | Theorems.hex_58.hex_26.Thm_InfoRelaxTS_Gap_lemma_5_mu
-- name    : InfoRelaxTS.Gap.lemma_5_mu
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:47:19.30732+00:00
-- url     : https://prove2.me/theorems/58264f59-1973-57d4-b092-c1c64c05cb26
-- title:
--   Lemma 5 (214) at any proper belief: $\mu_a$ is $\sqrt{L/\nu}$-sub-Gaussian and $\bar\mu_a(\xi,\nu)=\xi/\nu$
-- statement:
--   This is the first half of Lemma 5 of Min, Maglaras and Moallemi, stated at an arbitrary proper conjugate belief rather than only at the initial one.
--
--   Let arm $a$ have natural-exponential-family rewards with reference measure $h_a$ and log-partition function $A_a$, normalized so that $\int e^{\theta r}h_a(dr)=e^{A_a(\theta)}$ for every $\theta\in\mathbb R$, and suppose $A_a$ is $C^2$ with $A_a''\le L$ on $\mathbb R$. Let $(\xi,\nu)$ be a belief with $\nu>0$ for which the conjugate density $\theta\mapsto e^{\xi\theta-\nu A_a(\theta)}$ is Lebesgue integrable, and let $\mathcal P_a(\xi,\nu)$ be the corresponding prior. Then:
--
--   1. $\mathcal P_a(\xi,\nu)$ is a probability measure and the conditional mean reward $\mu_a(\theta)=\mathbb E[R_{a,n}\mid\theta_a=\theta]$ is integrable under it;
--   2. the predictive mean reward is $\bar\mu_a(\xi,\nu)=\mathbb E_{(\xi,\nu)}[\mu_a(\theta_a)]=\xi/\nu$;
--   3. $\mu_a(\theta_a)$ is $\sqrt{L/\nu}$-sub-Gaussian under the prior:
--
--   $$
--   \mathbb E_{(\xi,\nu)}\big[\exp\big(\lambda(\mu_a(\theta_a)-\bar\mu_a)\big)\big]\le\exp\Big(\frac{L\lambda^2}{2\nu}\Big)\qquad\forall\lambda\in\mathbb R .
--   $$
--
--   In the proof of Theorem 3 the posterior of arm $a$ after $N$ observations is again a conjugate belief $(\xi+R_{a,1}+\dots+R_{a,N},\nu+N)$, so this statement provides the conditional sub-Gaussianity of $\mu_a$ given the past, with variance proxy $L/(\nu+N)$, used for the confidence widths $\Delta_t(a,\infty)$ of (253)–(256).
--
--   **Formalization Note** The variance proxy is `Real.toNNReal (L / ν)` in Mathlib's `HasSubgaussianMGF`, whose two fields are the integrability of every exponential moment and the bound on the moment generating function.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.4.3, pp. 67-68, Lemma 5, eq. (214) and its proof (216)-(224)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem lemma_5_mu {K : ℕ} (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    IsProbabilityMeasure (prior M a yb) ∧ Integrable (mu M a) (prior M a yb) ∧
    muBar M a yb = yb.1 / yb.2 ∧
    HasSubgaussianMGF (fun θ => mu M a θ - muBar M a yb) (Real.toNNReal (L / yb.2))
      (prior M a yb) := by sorry

end InfoRelaxTS.Gap
