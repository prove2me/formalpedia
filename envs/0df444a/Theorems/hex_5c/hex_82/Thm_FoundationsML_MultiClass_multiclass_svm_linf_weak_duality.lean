-- Prove2me | Theorems.hex_5c.hex_82.Thm_FoundationsML_MultiClass_multiclass_svm_linf_weak_duality
-- name    : FoundationsML.MultiClass.multiclass_svm_linf_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:46:40.848278+00:00
-- url     : https://prove2.me/theorems/5c820dd2-2408-5048-a956-e1b211972afb
-- title:
--   Exercise 9.2: dual of the $p=\infty$ multi-class SVM (weak duality)
-- statement:
--   This is the dual of the multi-class SVM defined with the $p=\infty$ group norm (Exercise 9.2), stated as weak duality.
--
--   Let $E$ be a real inner-product (feature) space, $\Phi:\mathcal X\to E$ a feature map, $(x_1,y_1),\dots,(x_m,y_m)$ a sample with labels in $[k]$ ($k\ge1$), and $C\in\mathbb R$. The multi-class SVM with hypotheses constrained by $\|W\|_{\mathbb H,\infty}=\max_{l}\|w_l\|$ is the primal problem
--   $$
--   \min_{W,\xi}\ \tfrac12\Bigl(\max_{l\in[k]}\|w_l\|\Bigr)^2+C\sum_{i=1}^m\xi_i
--   \quad\text{s.t.}\quad \langle w_{y_i},\Phi(x_i)\rangle\ge\langle w_l,\Phi(x_i)\rangle+1-\xi_i\ \ (l\neq y_i),\qquad \xi_i\ge0 .
--   $$
--   Its Lagrange dual, in the Crammer–Singer parametrization of the multipliers, is
--   $$
--   \max_{a}\ \sum_{i=1}^m a_{i,y_i}-\frac12\Bigl(\sum_{l=1}^k\Bigl\|\sum_{i=1}^m a_{il}\,\Phi(x_i)\Bigr\|\Bigr)^2
--   \quad\text{s.t.}\quad 0\le a_{i,y_i}\le C,\ \ a_{ij}\le0\ (j\neq y_i),\ \ \sum_{j}a_{ij}=0 .
--   $$
--   The squared $\ell_\infty$ group norm of the primal becomes the squared $\ell_1$ group norm $\bigl(\sum_l\|\cdot\|\bigr)^2$ in the dual, since $\tfrac12\|\cdot\|_{\infty}^2$ and $\tfrac12\|\cdot\|_{1}^2$ are convex conjugates. For $p=2$, both terms are $\sum_l\|\cdot\|^2$ and one recovers the dual of Section 9.3.1.
--
--   **Theorem (weak duality).** For every primal-feasible $(W,\xi)$ and every dual-feasible $a$,
--   $$
--   \sum_{i} a_{i,y_i}-\frac12\Bigl(\sum_{l}\Bigl\|\sum_{i} a_{il}\Phi(x_i)\Bigr\|\Bigr)^2\ \le\ \tfrac12\Bigl(\max_{l}\|w_l\|\Bigr)^2+C\sum_i\xi_i .
--   $$
--
--   **Formalization Note** The maximum over labels is `Finset.sup'` over `Fin k`, which is nonempty because $k\ge1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.2, p. 237 ("Derive the dual optimization of the multi-class classification algorithm defined with p = ∞"); hypothesis set H_{K,p} of Section 9.2 (p. 219) and the multi-class SVM primal/dual of Section 9.3.1 (pp. 221-222)

import Mathlib

namespace FoundationsML.MultiClass

theorem multiclass_svm_linf_weak_duality {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m k : ℕ}
    (hk : 0 < k) (Φ : X → E) (x : Fin m → X) (y : Fin m → Fin k) (C : ℝ)
    (W : Fin k → E) (ξ : Fin m → ℝ) (hξ : ∀ i, 0 ≤ ξ i)
    (hfeas : ∀ i, ∀ l, l ≠ y i →
      inner ℝ (W l) (Φ (x i)) + 1 - ξ i ≤ inner ℝ (W (y i)) (Φ (x i)))
    (a : Fin m → Fin k → ℝ) (ha1 : ∀ i, 0 ≤ a i (y i) ∧ a i (y i) ≤ C)
    (ha2 : ∀ i, ∀ j, j ≠ y i → a i j ≤ 0) (ha3 : ∀ i, ∑ j, a i j = 0) :
    ∑ i, a i (y i) - (1 / 2) * (∑ l, ‖∑ i, a i l • Φ (x i)‖) ^ 2 ≤
      (1 / 2) * ((Finset.univ : Finset (Fin k)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun l => ‖W l‖) ^ 2 + C * ∑ i, ξ i := by sorry

end FoundationsML.MultiClass
