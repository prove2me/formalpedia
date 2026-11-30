-- Prove2me | Theorems.hex_99.hex_26.Thm_FoundationsML_MultiClass_deepboost_symmetric_family_drops_nonnegativity_eq4
-- name    : FoundationsML.MultiClass.deepboost_symmetric_family_drops_nonnegativity_eq4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:15.073059+00:00
-- url     : https://prove2.me/theorems/9926bba4-c70f-56a5-a95a-7084c9838520
-- title:
--   Symmetric hypothesis sets: the nonnegative DeepBoost problem over $\{\pm h_j\}$ is equivalent to minimizing $F(\alpha)$ of Eq. (4)
-- statement:
--   This theorem makes precise the step in Section 3.1 of Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014) where the non-negativity constraint on the mixture weights is dropped. The hypothesis sets are symmetric, so $\alpha_th_t=(-\alpha_t)(-h_t)$, and nonnegative weights on the family $\{h_1,\dots,h_N,-h_1,\dots,-h_N\}$ are equivalent to signed weights on $\{h_1,\dots,h_N\}$ with an $L_1$-type penalty.
--
--   **Setting.**
--
--   - $\Phi:\mathbb R\to\mathbb R$ is any surrogate loss.
--   - $(x_1,y_1),\dots,(x_m,y_m)$ is a labeled sample.
--   - $h_1,\dots,h_N$ are base functions, and $\Lambda_1,\dots,\Lambda_N\ge0$ are their penalties ($\Lambda_j=\lambda r_j+\beta$ in Eq. (3)).
--
--   Define the objective of Eq. (4),
--   $$
--   F(\alpha)=\frac1m\sum_{i=1}^m\Phi\Big(1-y_i\sum_{j=1}^N\alpha_jh_j(x_i)\Big)+\sum_{j=1}^N\Lambda_j|\alpha_j|,\qquad\alpha\in\mathbb R^N .
--   $$
--   Define also the objective over the symmetrized family, with weights $\beta_j$ on $h_j$ and $\gamma_j$ on $-h_j$, where $-h_j$ carries the same penalty $\Lambda_j$:
--   $$
--   G(\beta,\gamma)=\frac1m\sum_{i=1}^m\Phi\Big(1-y_i\Big(\sum_j\beta_jh_j(x_i)+\sum_j\gamma_j(-h_j)(x_i)\Big)\Big)+\sum_j\Lambda_j\beta_j+\sum_j\Lambda_j\gamma_j .
--   $$
--
--   **Statement.** Write $\alpha^+=\max(\alpha,0)$ and $\alpha^-=\max(-\alpha,0)$ coordinatewise.
--
--   1. For every $\alpha$, $G(\alpha^+,\alpha^-)=F(\alpha)$.
--   2. For all $\beta,\gamma\ge0$, $F(\beta-\gamma)\le G(\beta,\gamma)$.
--   3. $\alpha$ minimizes $F$ over $\mathbb R^N$ if and only if $(\alpha^+,\alpha^-)$ minimizes $G$ over $\beta,\gamma\ge0$.
--   4. If $(\beta,\gamma)$ minimizes $G$ over $\beta,\gamma\ge0$, then $\beta-\gamma$ minimizes $F$.
--
--   In particular, the two problems have the same optimal value. This justifies running coordinate descent on the unconstrained convex objective (4), which is what DeepBoost does.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 3.1, passage from the objective G(alpha) over {h_1,...,h_N} to Eq. (4): 'we can drop the requirement alpha >= 0 since the hypothesis sets are symmetric and alpha_t h_t = (-alpha_t)(-h_t). For each hypothesis h, we keep either h or -h', with Lambda_j = lambda r_j + beta (Eq. (3)) and F(alpha) as in Eq. (4)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deepboost_symmetric_family_drops_nonnegativity_eq4 {X : Type*} {m N : ℕ} (Φ : ℝ → ℝ) (x : Fin m → X) (y : Fin m → ℝ)
    (h : Fin N → X → ℝ) (Λ : Fin N → ℝ) (hΛ : ∀ j, 0 ≤ Λ j) :
    let F : (Fin N → ℝ) → ℝ := fun α =>
      (1 / (m : ℝ)) * (∑ i, Φ (1 - y i * ∑ j, α j * h j (x i))) + ∑ j, Λ j * |α j|
    let G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun β γ =>
      (1 / (m : ℝ)) * (∑ i, Φ (1 - y i * (∑ j, β j * h j (x i) + ∑ j, γ j * (-h j (x i))))) +
        (∑ j, Λ j * β j + ∑ j, Λ j * γ j)
    (∀ α, G (fun j => max (α j) 0) (fun j => max (-α j) 0) = F α) ∧
    (∀ β γ : Fin N → ℝ, (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) → F (β - γ) ≤ G β γ) ∧
    (∀ α, (∀ α', F α ≤ F α') ↔
      (∀ β γ : Fin N → ℝ, (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) →
        G (fun j => max (α j) 0) (fun j => max (-α j) 0) ≤ G β γ)) ∧
    (∀ β γ : Fin N → ℝ, (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) →
      (∀ β' γ' : Fin N → ℝ, (∀ j, 0 ≤ β' j) → (∀ j, 0 ≤ γ' j) → G β γ ≤ G β' γ') →
      ∀ α', F (β - γ) ≤ F α') := by sorry

end FoundationsML.MultiClass
