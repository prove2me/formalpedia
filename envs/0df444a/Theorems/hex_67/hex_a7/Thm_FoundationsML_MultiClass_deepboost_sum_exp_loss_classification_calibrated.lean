-- Prove2me | Theorems.hex_67.hex_a7.Thm_FoundationsML_MultiClass_deepboost_sum_exp_loss_classification_calibrated
-- name    : FoundationsML.MultiClass.deepboost_sum_exp_loss_classification_calibrated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:15:06.257145+00:00
-- url     : https://prove2.me/theorems/67a7a27c-aa29-53ca-bc86-b137c08ad611
-- title:
--   The $F_{\mathrm{sum}}$ exponential loss is classification-calibrated: minimizer $s^\star=\tfrac12\log p$, value $e((\sum\sqrt{p_z})^2-1)$, explicit gap
-- statement:
--   Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 5) state that "$F_{\mathrm{sum}}$ is consistent". With $\Phi=\exp$, the $F_{\mathrm{sum}}$ loss of an example $(x,y)$ with scores $s=f(x,\cdot)$ is
--   $$\sum_{z\ne y}e^{\,1-(s_y-s_z)}.$$
--   This is the *pairwise comparison method* of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.1, Eq. (10)) with $\varphi(v)=e^{1-v}$. Zhang's Theorems 5 and 6 show that this method is order preserving and infinite-sample consistent. This theorem proves the pointwise statement behind both results for the exponential loss, with the minimizer, the minimum value and an explicit calibration gap.
--
--   **Setting.** Let $\mathcal Y=\{1,\dots,k\}$, and let $p\in\mathbb R^k$ be a conditional label distribution with every $p_y>0$ and $\sum_yp_y=1$. For scores $s\in\mathbb R^k$, the conditional $F_{\mathrm{sum}}$ risk is
--   $$
--   C_p(s)=\sum_{y}p_y\sum_{z\ne y}e^{\,1-(s_y-s_z)} .
--   $$
--   Let $s^\star_z=\tfrac12\log p_z$, and write $\Sigma=\sum_z\sqrt{p_z}$.
--
--   **Statement.**
--
--   1. For every $s$,
--   $$C_p(s)=e\Big(\big(\textstyle\sum_ze^{s_z}\big)\big(\sum_yp_ye^{-s_y}\big)-1\Big).$$
--   2. $C_p(s^\star)=e(\Sigma^2-1)$, and $C_p(s^\star)\le C_p(s)$ for every $s$. So $s^\star$ minimizes the conditional risk. Its scores are ordered exactly as the class probabilities, which is order preservation.
--   3. (Calibration.) Let $p_t<p_m$. Every $s$ that does not score $m$ above $t$, that is with $s_m\le s_t$, satisfies
--   $$
--   C_p(s)\ \ge\ C_p(s^\star)+e\Big[\big(\Sigma-\sqrt{p_t}-\sqrt{p_m}+\sqrt{2(p_t+p_m)}\big)^2-\Sigma^2\Big],
--   $$
--   and the bracket is strictly positive.
--
--   In particular, the infimum of $C_p$ over score vectors that predict a label $t$ with $p_t<\max_yp_y$ (all such vectors satisfy $s_m\le s_t$ for a most likely label $m$) exceeds the global minimum by a fixed positive margin. This is the condition of Zhang's Theorem 6, $\inf\{W(q,f):f_1\ge f_2\}>W^\ast(q)$ whenever $q_1<q_2$. Hence minimizing the $F_{\mathrm{sum}}$ exponential risk over all measurable scoring functions yields Bayes-consistent classifiers.
--
--   **Formalization Note.** The inner sum over $z\ne y$ is written over all $z$, with the term $z=y$ set to $0$. Labels are `Fin k`. Positivity of every $p_y$ makes the minimizer $s^\star$ finite.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 5: 'Fsum is consistent' (F_sum, Eq. (6), with Phi = exp); Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.1, Eq. (10) (pairwise comparison method), Theorem 5 (order preserving) and Theorem 6 (infinite-sample consistency: inf{W(q,f): f_1 >= f_2} > W*(q) when q_1 < q_2), here for phi(v) = exp(1 - v)

import Mathlib

namespace FoundationsML.MultiClass

open Finset Real

theorem deepboost_sum_exp_loss_classification_calibrated (k : ℕ) (p : Fin k → ℝ) (hp : ∀ y, 0 < p y) (hp1 : ∑ y, p y = 1) :
    let C : (Fin k → ℝ) → ℝ := fun s =>
      ∑ y, p y * ∑ z, (if z = y then 0 else Real.exp (1 - (s y - s z)))
    let sStar : Fin k → ℝ := fun z => Real.log (p z) / 2
    (∀ s, C s = Real.exp 1 *
      ((∑ z, Real.exp (s z)) * (∑ y, p y * Real.exp (-s y)) - 1)) ∧
    C sStar = Real.exp 1 * ((∑ z, Real.sqrt (p z)) ^ 2 - 1) ∧
    (∀ s, C sStar ≤ C s) ∧
    (∀ t m : Fin k, p t < p m → ∀ s, s m ≤ s t →
      C sStar + Real.exp 1 * ((∑ z, Real.sqrt (p z) - Real.sqrt (p t) - Real.sqrt (p m) +
          Real.sqrt (2 * (p t + p m))) ^ 2 - (∑ z, Real.sqrt (p z)) ^ 2) ≤ C s ∧
      0 < (∑ z, Real.sqrt (p z) - Real.sqrt (p t) - Real.sqrt (p m) +
          Real.sqrt (2 * (p t + p m))) ^ 2 - (∑ z, Real.sqrt (p z)) ^ 2) := by sorry

end FoundationsML.MultiClass
