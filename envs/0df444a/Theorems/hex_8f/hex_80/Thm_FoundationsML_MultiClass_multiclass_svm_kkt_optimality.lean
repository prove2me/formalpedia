-- Prove2me | Theorems.hex_8f.hex_80.Thm_FoundationsML_MultiClass_multiclass_svm_kkt_optimality
-- name    : FoundationsML.MultiClass.multiclass_svm_kkt_optimality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:55.715051+00:00
-- url     : https://prove2.me/theorems/8f809d13-906a-4663-bd96-09ed8d5c1d09
-- title:
--   Multi-class SVM: KKT conditions certify primal and dual optimality (zero duality gap)
-- statement:
--   This is the sufficiency direction of the KKT conditions for the multi-class SVM of Section 9.3.1. It shows that primal and dual solutions related by the KKT conditions have equal objective values, so both are optimal.
--
--   Use the notation of the multi-class SVM primal and dual problems (p. 221-222): feature map $\Phi:\mathcal X\to\mathbb H$, kernel $K(x,x')=\Phi(x)\cdot\Phi(x')$, sample $((x_i,y_i))_{i\le m}$ with $y_i\in[k]$, and $C\in\mathbb R$. Let $(W,\xi)$ be primal feasible and $\alpha\in\mathbb R^{m\times k}$ dual feasible ($0\le\alpha_{iy_i}\le C$, $\alpha_{ij}\le0$ for $j\ne y_i$, $\alpha_i\cdot\mathbf 1=0$). Suppose that
--
--   1. (stationarity) $w_l=\sum_{i=1}^m\alpha_{il}\,\Phi(x_i)$ for every $l\in[k]$;
--   2. (complementary slackness for the margin constraints) $\alpha_{il}\big(w_{y_i}\cdot\Phi(x_i)-w_l\cdot\Phi(x_i)-1+\xi_i\big)=0$ for all $i$ and $l\ne y_i$;
--   3. (complementary slackness for $\xi_i\ge0$) $\xi_i\,(C-\alpha_{iy_i})=0$ for all $i$.
--
--   Then the dual objective at $\alpha$ equals the primal objective at $(W,\xi)$:
--   $$
--   \sum_{i}\alpha_{iy_i}-\frac12\sum_{i,j}(\alpha_i\cdot\alpha_j)K(x_i,x_j)=\frac12\sum_l\|w_l\|^2+C\sum_i\xi_i .
--   $$
--   Consequently, $(W,\xi)$ minimizes the primal objective among all primal-feasible pairs, and $\alpha$ maximizes the dual objective among all dual-feasible matrices.
--
--   Stationarity gives the kernel expansion $w_l\cdot\Phi(x)=\sum_i\alpha_{il}K(x_i,x)$. The learned decision function $x\mapsto\operatorname{argmax}_l w_l\cdot\Phi(x)$ can therefore be evaluated with the kernel alone, as stated in the book.
--
--   **Formalization Note** Same encoding as `FoundationsML.MultiClass.multiclass_svm_weak_duality`: $\alpha_i\cdot e_{y_i}$ is `a i (y i)` and $K(x_i,x_j)$ is `inner ℝ (Φ (x i)) (Φ (x j))`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.1, primal problem (p. 221), KKT discussion and dual problem (pp. 221-222)

import Mathlib

namespace FoundationsML.MultiClass

theorem multiclass_svm_kkt_optimality {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m k : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Fin k) (C : ℝ)
    (W : Fin k → E) (ξ : Fin m → ℝ) (hξ : ∀ i, 0 ≤ ξ i)
    (hfeas : ∀ i, ∀ l, l ≠ y i →
      inner ℝ (W l) (Φ (x i)) + 1 - ξ i ≤ inner ℝ (W (y i)) (Φ (x i)))
    (a : Fin m → Fin k → ℝ) (ha1 : ∀ i, 0 ≤ a i (y i) ∧ a i (y i) ≤ C)
    (ha2 : ∀ i, ∀ j, j ≠ y i → a i j ≤ 0) (ha3 : ∀ i, ∑ j, a i j = 0)
    (hW : ∀ l, W l = ∑ i, a i l • Φ (x i))
    (hcs1 : ∀ i, ∀ l, l ≠ y i → a i l *
      (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)) - 1 + ξ i) = 0)
    (hcs2 : ∀ i, ξ i * (C - a i (y i)) = 0) :
    (∑ i, a i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a i l * a j l) * inner ℝ (Φ (x i)) (Φ (x j)) =
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ξ i) ∧
    (∀ (W' : Fin k → E) (ξ' : Fin m → ℝ), (∀ i, 0 ≤ ξ' i) →
      (∀ i, ∀ l, l ≠ y i → inner ℝ (W' l) (Φ (x i)) + 1 - ξ' i ≤ inner ℝ (W' (y i)) (Φ (x i))) →
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ξ i ≤ (1 / 2) * ∑ l, ‖W' l‖ ^ 2 + C * ∑ i, ξ' i) ∧
    (∀ a' : Fin m → Fin k → ℝ, (∀ i, 0 ≤ a' i (y i) ∧ a' i (y i) ≤ C) →
      (∀ i, ∀ j, j ≠ y i → a' i j ≤ 0) → (∀ i, ∑ j, a' i j = 0) →
      ∑ i, a' i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a' i l * a' j l) * inner ℝ (Φ (x i)) (Φ (x j)) ≤
      ∑ i, a i (y i) - (1 / 2) * ∑ i, ∑ j, (∑ l, a i l * a j l) * inner ℝ (Φ (x i)) (Φ (x j))) := by sorry

end FoundationsML.MultiClass
