-- Prove2me | Theorems.hex_98.hex_64.Thm_FoundationsML_MultiClass_adaboost_margin_cost_exponential_product_bound
-- name    : FoundationsML.MultiClass.adaboost_margin_cost_exponential_product_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:32.024025+00:00
-- url     : https://prove2.me/theorems/9864466b-1aa9-5123-8131-205b38820456
-- title:
--   AdaBoost example: $P_n\varphi(\tilde f_S/\delta)\le P_ne^{-y\sum\alpha_kh_k}=\prod_k2\sqrt{e_k(1-e_k)}$ with $\delta=(\sum\alpha_k)^{-1}\wedge1$
-- statement:
--   This is the AdaBoost example after Koltchinskii and Panchenko's Theorem 12. It bounds the empirical margin-cost term of their bound for the AdaBoost classifier by the classical product of normalization factors.
--
--   Run AdaBoost for $T\ge0$ rounds on a sample $(x_1,y_1),\dots,(x_m,y_m)$ with labels $y_i\in\{\pm1\}$, using base classifiers $h_t$ with values in $\{\pm1\}$. Let $e_t$ be the weighted training error of $h_t$ under AdaBoost's distribution at round $t$, and assume $0<e_t\le1/2$. Let $\alpha_t=\tfrac12\log\frac{1-e_t}{e_t}$, $f=\sum_t\alpha_th_t$, and $A=\sum_t\alpha_t$. The paper's classifier is $f_S=f/A$, and its margin parameter is $\delta=\min\{A^{-1},1\}$. Let
--   $$
--   \varphi(u)=e^{-\max\{u,0\}} .
--   $$
--   Then:
--
--   1. $\varphi$ is non-increasing, $\varphi\ge1$ on $(-\infty,0]$ (hence $\varphi\ge I_{(-\infty,0]}$), $\varphi$ is $1$-Lipschitz, and $\varphi(u)\le e^{-u}$. These are the conditions on $\varphi$ in Theorem 12, with $L(\varphi)=1$;
--   2. the margin-cost term is dominated by the exponential loss:
--   $$
--   \frac1m\sum_{i=1}^m\varphi\Big(\frac{y_if_S(x_i)}{\delta}\Big)\le\frac1m\sum_{i=1}^me^{-y_if(x_i)};
--   $$
--   3. the exponential loss equals the product of the normalization factors:
--   $$
--   \frac1m\sum_{i=1}^me^{-y_if(x_i)}=\prod_{t=1}^T2\sqrt{e_t(1-e_t)};
--   $$
--   4. the total weight is
--   $$
--   A=\log\prod_{t=1}^T\sqrt{\frac{1-e_t}{e_t}} .
--   $$
--
--   Plugging items 2–4 into Theorem 12 gives the paper's bound for AdaBoost in terms of $\prod_t2\sqrt{e_t(1-e_t)}$ and $\log\prod_t\sqrt{(1-e_t)/e_t}$. The paper only says such a $\varphi$ exists. The explicit choice above also makes the first inequality in item 2 valid; for a general $\varphi$ that exceeds $1$ on negative arguments it can fail when $A<1$.
--
--   **Formalization Note** AdaBoost is encoded by the platform definitions of the Foundations of ML Boosting library (`AdaBoostDist`, `AdaBoostEpsilon`, `AdaBoostAlpha`, `AdaBoostEnsemble`), indexed from $t=0$. In the degenerate case $A=0$ (all $e_t=1/2$), Lean's division gives $f_S=0$ and $\delta=0$, and item 2 holds with both sides equal to $1$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 5, Example (AdaBoost), pp. 26-27: 'choose a decreasing function phi, satisfying all the conditions of Theorem 12 with L(phi) = 1 and such that phi(u) <= e^{-u} ... Let us also set delta := 1/sum alpha_k ^ 1. Then ... phi(y sum alpha_k h_k(x) / (delta sum alpha_k)) <= phi(y sum alpha_k h_k(x)) <= exp{-y sum alpha_k h_k(x)} ... P_n exp{-y sum alpha_k h_k(x)} = prod 2 sqrt(e_k(1-e_k)). We also have sum alpha_k = log prod sqrt((1-e_k)/e_k)'

import Mathlib
import Definitions.hex_f8.hex_7a.Def_FoundationsML_Boosting_AdaBoostEnsemble
import Definitions.hex_ef.hex_9b.Def_FoundationsML_Boosting_AdaBoostEpsilon

namespace FoundationsML.MultiClass

open FoundationsML.Boosting
theorem adaboost_margin_cost_exponential_product_bound {X : Type} {m : ℕ} (hm : 0 < m) (S : Fin m → X) (y : Fin m → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (T : ℕ) (h : ℕ → X → ℝ)
    (hh : ∀ t < T, ∀ x, h t x = 1 ∨ h t x = -1)
    (hε : ∀ t < T, 0 < AdaBoostEpsilon S y h t ∧ AdaBoostEpsilon S y h t ≤ 1 / 2) :
    let A := ∑ t ∈ Finset.range T, AdaBoostAlpha (AdaBoostEpsilon S y h t)
    let δ := min (1 / A) 1
    let φ : ℝ → ℝ := fun u => Real.exp (-max u 0)
    (Antitone φ ∧ (∀ u, u ≤ 0 → 1 ≤ φ u) ∧ (∀ u v, |φ u - φ v| ≤ |u - v|) ∧
        ∀ u, φ u ≤ Real.exp (-u)) ∧
      (1 / (m : ℝ)) * ∑ i, φ (y i * (AdaBoostEnsemble S y h T (S i) / A) / δ) ≤
        (1 / (m : ℝ)) * ∑ i, Real.exp (-(y i * AdaBoostEnsemble S y h T (S i))) ∧
      (1 / (m : ℝ)) * ∑ i, Real.exp (-(y i * AdaBoostEnsemble S y h T (S i))) =
        ∏ t ∈ Finset.range T,
          2 * Real.sqrt (AdaBoostEpsilon S y h t * (1 - AdaBoostEpsilon S y h t)) ∧
      A = Real.log (∏ t ∈ Finset.range T,
          Real.sqrt ((1 - AdaBoostEpsilon S y h t) / AdaBoostEpsilon S y h t)) := by sorry

end FoundationsML.MultiClass
