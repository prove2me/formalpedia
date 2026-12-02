-- Prove2me | Theorems.hex_cd.hex_f5.Thm_InfoRelaxTS_Gap_remark_9_shift
-- name    : InfoRelaxTS.Gap.remark_9_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:34:07.415191+00:00
-- url     : https://prove2.me/theorems/cdf5c8b1-f850-55ab-8639-6c2dc10a9c72
-- title:
--   Remark 9 (194): after one reward, the remaining outcome has law $\mathcal I(y')$ at the updated belief
-- statement:
--   This is the one-step form of Remark 9, eq. (194), of Min, Maglaras and Moallemi: Bayes' rule for the outcome law of a conjugate natural-exponential-family bandit.
--
--   Consider $K$ arms with natural-exponential-family rewards $h_a(dr)e^{\theta_a r-A_a(\theta_a)}$, where every $A_a$ is $C^2$ with $A_a''\le L$. Let $y=(y_b)_b$ be a belief under which every arm's conjugate prior is proper. The outcome $\omega\sim\mathcal I(y)$ consists of, independently for each arm $b$, a parameter $\theta_b\sim\mathcal P_b(y_b)$ and an i.i.d. reward sequence $(R_{b,0},R_{b,1},\dots)$ with law $\mathcal R_b(\theta_b)$.
--
--   Fix an arm $a$, and let $r$ be the first reward of arm $a$. Conditionally on $R_{a,0}=r$, the outcome with arm $a$'s rewards shifted by one, $(R_{a,1},R_{a,2},\dots)$, has law $\mathcal I(y')$, where $y'$ is $y$ with arm $a$'s belief replaced by the Bayesian update $\mathcal U(y_a,r)=(\xi_a+r,\nu_a+1)$. Equivalently, for every measurable $F\ge0$,
--
--   $$
--   \mathbb E_{\mathcal I(y)}[F(\omega)]=\int\mathbb E_{\omega'\sim\mathcal I(y')}\big[F(r\triangleright_a\omega')\big]\,\mathbb P_{y_a}(R_{a,0}\in dr),
--   $$
--
--   where $r\triangleright_a\omega'$ prepends $r$ to arm $a$'s reward sequence in $\omega'$, and $\mathbb P_{y_a}(R_{a,0}\in dr)$ is the predictive law of the next reward of arm $a$.
--
--   This identity drives the recursive structure of the IRS penalties (Remarks 9–10 and Proposition 7, Appendix D.4.2): after an action, the remaining uncertainty is again an outcome law at the updated belief.
--
--   **Formalization Note** The shifted sequence $r\triangleright_a\omega'$ is written as the function $i\mapsto r$ if $i=0$ and $i\mapsto R'_{a,i-1}$ otherwise, inserted at coordinate $a$ with `Function.update`; the parameter $\theta_a$ is unchanged.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.4.2, Remark 9, eq. (194), p. 64

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem remark_9_shift {K : ℕ} (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K)
    (F : Outcome K → ENNReal) (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(I M y) =
      ∫⁻ r, ∫⁻ ω, F (Function.update ω a
          ((ω a).1, fun i => if i = 0 then r else (ω a).2 (i - 1)))
        ∂(I M (Function.update y a (U (y a) r))) ∂(predLaw M a (y a)) := by sorry

end InfoRelaxTS.Gap
