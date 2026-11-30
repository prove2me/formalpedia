-- Prove2me | Theorems.hex_69.hex_93.Thm_FoundationsML_MultiClass_continuous_code_lp_weak_duality
-- name    : FoundationsML.MultiClass.continuous_code_lp_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:25:47.178793+00:00
-- url     : https://prove2.me/theorems/699324c1-4453-5a05-adad-444f862548c1
-- title:
--   Continuous output codes via LP: weak duality for the $\ell_1$ and $\ell_\infty$ programs (Crammer–Singer, Section 5.1)
-- statement:
--   This is the linear-programming formulation of continuous output-code design for the $\ell_1$ and $\ell_\infty$ norms (Crammer–Singer, Section 5.1), together with weak duality for both programs.
--
--   Let $(x_1,y_1),\dots,(x_m,y_m)$ be a sample with labels $y_i\in\{1,\dots,k\}$, and let $\bar h(x_i)=(h_1(x_i),\dots,h_l(x_i))\in\mathbb R^l$ be the outputs of $l$ real-valued binary classifiers. A continuous code is a matrix $M\in\mathbb R^{k\times l}$ with rows $\bar M_r$, and the confidence is $K(\bar h(x_i),\bar M_r)=\bar h(x_i)\cdot\bar M_r$. Put $\delta_{i,r}=1$ if $y_i=r$ and $0$ otherwise, $b_{i,r}=1-\delta_{i,r}$, and fix $\beta\ge0$. Call $(M,\xi)$ *feasible* if
--
--   $$
--   \xi_i+\bar h(x_i)\cdot\bar M_{y_i}-\bar h(x_i)\cdot\bar M_r\ \ge\ b_{i,r}\qquad\text{for all } i,r .
--   $$
--
--   1. **($p=1$, reduction to Eq. (14).)** If $\alpha_{r,t}\ge\pm M_{r,t}$ for all $r,t$, then $\beta\sum_{r,t}|M_{r,t}|+\sum_i\xi_i\le\beta\sum_{r,t}\alpha_{r,t}+\sum_i\xi_i$, so the LP with auxiliary variables $\alpha$ has the same optimum as $\min\ \beta\|M\|_1+\sum_i\xi_i$.
--   2. **($p=1$, weak duality.)** Let $(M,\xi)$ be feasible with $\alpha_{r,t}\ge\pm M_{r,t}$, and let $\eta_{i,r},\gamma^\pm_{r,t}\ge0$ satisfy $\sum_r\eta_{i,r}=1$ for all $i$, $\gamma^+_{r,t}+\gamma^-_{r,t}=\beta$, and
--   $$
--   \sum_i h_t(x_i)\,[\delta_{y_i,r}-\eta_{i,r}]=-\gamma^+_{r,t}+\gamma^-_{r,t}\qquad\text{for all } r,t .
--   $$
--   Then
--   $$
--   \sum_{i,r}\eta_{i,r}\,b_{i,r}\ \le\ \beta\sum_{r,t}\alpha_{r,t}+\sum_i\xi_i .
--   $$
--   3. **($p=\infty$, weak duality.)** Let $(M,\xi)$ be feasible with a scalar $\alpha\ge\pm M_{r,t}$ for all $r,t$, and let $\eta,\gamma^\pm\ge0$ satisfy $\sum_r\eta_{i,r}=1$, $\sum_{t,r}(\gamma^+_{r,t}+\gamma^-_{r,t})=\beta$ and the same equality constraint as in 2. Then
--   $$
--   \sum_{i,r}\eta_{i,r}\,b_{i,r}\ \le\ \beta\,\alpha+\sum_i\xi_i .
--   $$
--
--   Thus the dual programs stated in the source give lower bounds on the soft-margin code-design objective $\beta\|M\|_p+\sum_i\xi_i$ for $p=1,\infty$.
--
--   **Formalization Note** Classes, coordinates and examples are indexed by `Fin k`, `Fin l`, `Fin m`. The values $h_t(x_i)$ are an arbitrary real matrix `h i t`. The constraint for $r=y_i$ forces $\xi_i\ge0$, so no separate sign constraint on $\xi$ is needed.
-- source:
--   Crammer and Singer, On the Learnability and Design of Output Codes for Multiclass Problems, COLT 2000, https://www.learningtheory.org/colt2000/papers/CrammerSinger.pdf, Section 5.1, pp. 39-40, Eqs. (11), (14) and the primal/dual LPs for p = 1 and p = infinity

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem continuous_code_lp_weak_duality {m k l : ℕ} (h : Fin m → Fin l → ℝ) (y : Fin m → Fin k) (β : ℝ) (hβ : 0 ≤ β) :
    let b : Fin m → Fin k → ℝ := fun i r => 1 - (if y i = r then 1 else 0)
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let score : (Fin k → Fin l → ℝ) → Fin m → Fin k → ℝ := fun M i r => ∑ t, h i t * M r t
    let Feas : (Fin k → Fin l → ℝ) → (Fin m → ℝ) → Prop := fun M ξ =>
      ∀ i r, b i r ≤ ξ i + score M i (y i) - score M i r
    -- (a) p = 1: the auxiliary variables `α ≥ ±M` can be taken to be `|M|`, so the LP is (14)
    (∀ (M : Fin k → Fin l → ℝ) (ξ : Fin m → ℝ) (α : Fin k → Fin l → ℝ), (∀ r t, M r t ≤ α r t ∧ -M r t ≤ α r t) →
      β * ∑ r, ∑ t, |M r t| + ∑ i, ξ i ≤ β * ∑ r, ∑ t, α r t + ∑ i, ξ i) ∧
    -- (b) p = 1: weak duality between the primal LP and its dual
    (∀ (M : Fin k → Fin l → ℝ) (ξ : Fin m → ℝ) (α : Fin k → Fin l → ℝ), Feas M ξ → (∀ r t, M r t ≤ α r t ∧ -M r t ≤ α r t) →
      ∀ (η : Fin m → Fin k → ℝ) (γp γm : Fin k → Fin l → ℝ),
        (∀ i r, 0 ≤ η i r) → (∀ r t, 0 ≤ γp r t ∧ 0 ≤ γm r t) → (∀ i, ∑ r, η i r = 1) →
        (∀ r t, γp r t + γm r t = β) →
        (∀ r t, ∑ i, h i t * (δ i r - η i r) = -γp r t + γm r t) →
        ∑ i, ∑ r, η i r * b i r ≤ β * ∑ r, ∑ t, α r t + ∑ i, ξ i) ∧
    -- (c) p = ∞: weak duality between the primal LP and its dual
    (∀ (M : Fin k → Fin l → ℝ) (ξ : Fin m → ℝ) (α : ℝ), Feas M ξ → (∀ r t, M r t ≤ α ∧ -M r t ≤ α) →
      ∀ (η : Fin m → Fin k → ℝ) (γp γm : Fin k → Fin l → ℝ),
        (∀ i r, 0 ≤ η i r) → (∀ r t, 0 ≤ γp r t ∧ 0 ≤ γm r t) → (∀ i, ∑ r, η i r = 1) →
        ∑ t, ∑ r, (γp r t + γm r t) = β →
        (∀ r t, ∑ i, h i t * (δ i r - η i r) = -γp r t + γm r t) →
        ∑ i, ∑ r, η i r * b i r ≤ β * α + ∑ i, ξ i) := by sorry

end FoundationsML.MultiClass
