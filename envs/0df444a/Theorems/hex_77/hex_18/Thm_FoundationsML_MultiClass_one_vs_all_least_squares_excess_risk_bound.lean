-- Prove2me | Theorems.hex_77.hex_18.Thm_FoundationsML_MultiClass_one_vs_all_least_squares_excess_risk_bound
-- name    : FoundationsML.MultiClass.one_vs_all_least_squares_excess_risk_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:19:16.450801+00:00
-- url     : https://prove2.me/theorems/7718054e-864e-528a-9a7d-9d90758f2b82
-- title:
--   One-versus-all least squares: excess multi-class error $\le\tfrac1{\sqrt2}\sqrt{\text{excess surrogate risk}}$
-- statement:
--   Mohri, Rostamizadeh and Talwalkar (*Foundations of Machine Learning*, 2nd ed., Section 9.4.1, p. 229) note that the one-versus-all rule $h(x)=\operatorname{argmax}_lf_l(x)$, Eq. (9.16), "is well-founded when the scores given by functions $f_l$ can be interpreted as confidence scores, that is when $f_l(x)$ is learned as an estimate of the probability of $x$ conditioned on class $l$". This theorem quantifies that statement for one-versus-all least squares. It follows Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3: Eqs. (14)–(15), Theorem 11 and Remark 12, which gives $c_\varphi=1/\sqrt2$ for $\varphi(v)=(1-v)^2$).
--
--   **Setting.**
--
--   - $\mu$ is a probability distribution on $\mathcal X$, and $\mathcal Y=\{1,\dots,K\}$.
--   - $\eta(x)=(\eta_1(x),\dots,\eta_K(x))$ is the vector of conditional class probabilities: $\eta_c\ge0$ and $\sum_c\eta_c(x)=1$. Each $\eta_c$ is measurable.
--   - $f(x)\in\mathbb R^K$ are the one-versus-all scores, and $T(x)$ is a measurable choice of $\operatorname{argmax}_cf_c(x)$.
--
--   With least squares, class $c$ is trained on targets $+1$ (class $c$) and $-1$ (other classes). The conditional surrogate risk of scores $g$ under $q\in\Lambda_K$ is
--   $$
--   W(q,g)=\sum_{c=1}^K\Big[q_c(1-g_c)^2+(1-q_c)(1+g_c)^2\Big].
--   $$
--   Write
--   $$
--   \Delta W(x)=\sum_c\big(f_c(x)-(2\eta_c(x)-1)\big)^2
--   \qquad\text{and}\qquad
--   e(x)=\max_c\eta_c(x)-\eta_{T(x)}(x).
--   $$
--   Here $e(x)$ is the conditional excess classification error of the rule $T$ at $x$. Its mean $\int e\,d\mu$ is the excess $0$-$1$ risk of the one-versus-all classifier over the Bayes risk.
--
--   **Statement.**
--
--   1. For all $q,g$,
--   $$W(q,g)=\sum_c\big(g_c-(2q_c-1)\big)^2+\sum_c4q_c(1-q_c).$$
--   So $\Delta W(x)=W(\eta(x),f(x))-\inf_gW(\eta(x),g)$ is the conditional excess surrogate risk, and the minimizing scores are $g_c=2q_c-1$, an increasing function of the class probability.
--   2. Pointwise, $0\le e(x)$ and $2e(x)^2\le\Delta W(x)$.
--   3. If $\Delta W$ is integrable, then
--   $$
--   \int e\,d\mu\ \le\ \frac1{\sqrt2}\Big(\int\Delta W\,d\mu\Big)^{1/2},
--   $$
--   that is,
--   $$\mathcal R_{0\text{-}1}(T\circ f)-\mathcal R^\ast\le\frac1{\sqrt2}\sqrt{\mathcal E_{\mathrm{LS}}(f)-\mathcal E_{\mathrm{LS}}^\ast} .$$
--
--   So driving the one-versus-all least-squares risk to its minimum drives the multi-class error to the Bayes error. The scores are then estimates $2\eta_c-1$ of the conditional probabilities, which is the justification of Eq. (9.16) described in the book.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., MIT Press 2018), Section 9.4.1, p. 229, Eq. (9.16) and the remark that OVA is well-founded when f_l estimates the class-conditional probability; quantified following Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.3, Eqs. (14)-(15), Theorem 11 and Remark 12 (phi(v)=(1-v)^2, V_phi(q)=4q(1-q), c_phi=1/sqrt 2)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset

theorem one_vs_all_least_squares_excess_risk_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x)) :
    let W : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun q g =>
      ∑ c, (q c * (1 - g c) ^ 2 + (1 - q c) * (1 + g c) ^ 2)
    let ΔW : X → ℝ := fun x => ∑ c, (f x c - (2 * η x c - 1)) ^ 2
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    (∀ q g, W q g = ∑ c, (g c - (2 * q c - 1)) ^ 2 + ∑ c, 4 * q c * (1 - q c)) ∧
    (∀ x, 0 ≤ e x ∧ 2 * e x ^ 2 ≤ ΔW x) ∧
    (Integrable ΔW μ → ∫ x, e x ∂μ ≤ Real.sqrt ((∫ x, ΔW x ∂μ) / 2)) := by sorry

end FoundationsML.MultiClass
