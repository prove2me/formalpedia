-- Prove2me | Theorems.hex_66.hex_df.Thm_FoundationsML_MultiClass_logistic_decoupled_loss_linear_error_one_fifth
-- name    : FoundationsML.MultiClass.logistic_decoupled_loss_linear_error_one_fifth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:03:37.922724+00:00
-- url     : https://prove2.me/theorems/66df8cc2-4f1b-5a6b-a45c-df1acbbd020a
-- title:
--   Logistic decoupled loss $L_{\mathrm{logit}}$ over linear scorers: realizable source, optimal scorer errs with probability $\ge 1/5$ (Long–Servedio, Section 4)
-- statement:
--   This is the explicit claim of Long and Servedio (*Consistency versus realizable H-consistency for multiclass classification*, ICML 2013, Section 4, p. 5) for the multiclass logistic decoupled loss
--   $$
--   L_{\mathrm{logit}}(y,h_1(x),\dots,h_k(x))=-h_y(x)+\sum_{z=1}^k\ln\big(1+e^{h_z(x)}\big),
--   $$
--   that is, $\ell(x)=\ln(1+e^x)$ in their Theorem 10. Zhang (2004, Section 4.4.2) showed that this loss is infinite-sample consistent over all measurable scoring functions. Over linear scoring functions, however, its minimizer can err with probability at least $1/5$ even on a realizable source.
--
--   **Statement.** There are eight points $x_0,\dots,x_7\in\mathbb R^2$ with labels $s=0,\dots,7$, and probabilities $p_s\ge0$ with $\sum_sp_s=1$, such that:
--
--   1. *(Realizable by linear functions.)* There are $w_0,\dots,w_7\in\mathbb R^2$ with $w_z\cdot x_s<w_s\cdot x_s$ for all $z\neq s$.
--   2. *(The optimal linear scorer errs with probability $\ge1/5$.)* There are $v_0,\dots,v_7\in\mathbb R^2$ minimizing the expected loss
--   $$
--   \Psi(V)=\sum_sp_s\Big(-v_s\cdot x_s+\sum_z\ln\big(1+e^{v_z\cdot x_s}\big)\Big)
--   $$
--   over all $V=(v_z)$. Moreover, every classifier $g$ that picks a maximizing score ($v_z\cdot x_s\le v_{g(s)}\cdot x_s$ for all $z$) has error probability
--   $$
--   \sum_{s:\,g(s)\neq s}p_s\ \ge\ \frac15 .
--   $$
--
--   This makes the constant in Theorem 10 explicit for $L_{\mathrm{logit}}$: the paper's $4\alpha$ equals $\frac15$ with $\alpha=\frac1{20}$, as stated in the paper.
-- source:
--   Long and Servedio, Consistency versus Realizable H-Consistency for Multiclass Classification, ICML 2013, http://proceedings.mlr.press/v28/long13.pdf, Section 4, p. 5 (claim: lower bound 1/5 on the error probability for algorithms minimizing L_logit, l(x)=ln(1+e^x)), via Theorem 10's construction with tau = 1

import Mathlib

namespace FoundationsML.MultiClass

theorem logistic_decoupled_loss_linear_error_one_fifth :
    ∃ (x : Fin 8 → Fin 2 → ℝ) (p : Fin 8 → ℝ) (Wt : Fin 8 → Fin 2 → ℝ),
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s z, z ≠ s → ∑ i, Wt z i * x s i < ∑ i, Wt s i * x s i) ∧
      ∃ V : Fin 8 → Fin 2 → ℝ,
        (∀ U : Fin 8 → Fin 2 → ℝ,
          ∑ s, p s * (-(∑ i, V s i * x s i) +
              ∑ z, Real.log (1 + Real.exp (∑ i, V z i * x s i))) ≤
            ∑ s, p s * (-(∑ i, U s i * x s i) +
              ∑ z, Real.log (1 + Real.exp (∑ i, U z i * x s i)))) ∧
        ∀ g : Fin 8 → Fin 8, (∀ s z, ∑ i, V z i * x s i ≤ ∑ i, V (g s) i * x s i) →
          1 / 5 ≤ ∑ s, if g s = s then 0 else p s := by sorry

end FoundationsML.MultiClass
