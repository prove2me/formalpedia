-- Prove2me | Theorems.hex_9f.hex_2c.Thm_FoundationsML_MultiClass_erm_risk_consistency_nested_classes
-- name    : FoundationsML.MultiClass.erm_risk_consistency_nested_classes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:27:40.400819+00:00
-- url     : https://prove2.me/theorems/9f2cfcf5-8809-55f8-9bb7-96c164d66596
-- title:
--   Nested classes: $\inf_C R\le a_n\le\inf_{C_n}R+c_n$, $c_n\to0$ $\Rightarrow$ $a_n\to\inf_C R$ (Zhang, proof of Theorem 20)
-- statement:
--   This is the limiting step in the proof of Theorem 20 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 5). With growing regularization balls, the expected risk of the empirical minimizer converges to the best risk over the whole model.
--
--   **Setting.**
--
--   - $R$ is a real-valued risk on a set of predictors.
--   - $C$ is the model, Zhang's $H\cap B_\Omega$, and $R$ is bounded below on $C$.
--   - $C_0\subseteq C_1\subseteq\cdots$ are nested classes with $\bigcup_nC_n=C$ and $C_0\neq\emptyset$. In Zhang's setting $C_n=H_{A_n,K}\cap B_\Omega$ with $A_n\uparrow\infty$; the union is all of $C$ when $A_n\to\infty$ and the $A_n$ increase.
--   - $a_n$ is the expected risk $\mathbb E_{Q_n}R(\hat f)$ of the estimator.
--
--   **Statement.** Suppose that for every $n$,
--   $$
--   \inf_{f\in C}R(f)\ \le\ a_n\ \le\ \inf_{f\in C_n}R(f)+c_n ,
--   $$
--   where $c_n\to0$. Then
--   $$
--   \lim_{n\to\infty}a_n=\inf_{f\in C}R(f).
--   $$
--
--   In Zhang's proof the upper bound is the oracle inequality with $c_n=2C\sqrt K\gamma_{A_n}A_n\ln^{3/2}n/\sqrt n$, which tends to $0$ by the hypothesis on $A_n$. The lower bound holds because $\hat f\in C_n\subseteq C$. The theorem shows $\inf_{C_n}R\to\inf_CR$, which is the step "$\lim_nE_{X,Y}\Psi_Y(f^{(n)}(X))=\inf_{f\in H\cap B_\Omega}E_{X,Y}\Psi_Y(f(X))$" in the paper. No minimizer $f^{(n)}$ over $C_n$ needs to exist.
--
--   **Formalization Note.** Infima are `sInf` of images of sets in $\mathbb R$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, pp. 1243-1244, Theorem 20 and its proof (limit step)

import Mathlib

namespace FoundationsML.MultiClass

open Filter Topology

theorem erm_risk_consistency_nested_classes {F : Type*} (R : F → ℝ) (C : Set F) (Cn : ℕ → Set F)
    (hmono : Monotone Cn) (hU : ⋃ n, Cn n = C) (hne : (Cn 0).Nonempty)
    (hbdd : BddBelow (R '' C)) (a c : ℕ → ℝ)
    (hlow : ∀ n, sInf (R '' C) ≤ a n) (hup : ∀ n, a n ≤ sInf (R '' Cn n) + c n)
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 (sInf (R '' C))) := by sorry

end FoundationsML.MultiClass
