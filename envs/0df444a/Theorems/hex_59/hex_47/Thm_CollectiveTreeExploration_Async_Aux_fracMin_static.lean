-- Prove2me | Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static
-- name    : CollectiveTreeExploration.Async.Aux.fracMin_static
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:18.204292+00:00
-- url     : https://prove2.me/theorems/5947778d-32e5-508b-aaea-f326e0d9cd7d
-- title:
--   Fractional minimizer of the power regularizer: existence, uniqueness, positivity and first-order characterization
-- statement:
--   Let $T$ be a tree of the continuous tree-mining game: a finite rooted tree with positive edge lengths $d_u$ in which every non-root internal vertex has at least two children. Fix $k\ge 2$, put $\varepsilon=\log(4/3)/\log(2k)$ and $p=1+\varepsilon$, and consider the multiscale power regularizer
--
--   $$\Phi_T(y)=\sum_{u\ne r} d_u\,y_u^{p},\qquad y_u=\sum_{\ell\in L_u} y_\ell ,$$
--
--   on fractional configurations $y\ge 0$ supported on the leaves with $\sum_\ell y_\ell=k$. Let $y^\star$ denote the chosen minimizer.
--
--   1. $y^\star$ is a minimizer of $\Phi_T$, and it is the only one.
--   2. $y^\star_\ell>0$ for every leaf $\ell$.
--   3. (First-order condition) For every leaf $\ell$,
--   $$\sum_{u\in \ell\to r} d_u\,(y^\star_u)^{\varepsilon}=\frac{\Phi_T(y^\star)}{k}.$$
--   4. (Converse) If a fractional configuration $y$ is positive on every leaf and the sums $\sum_{u\in\ell\to r} d_u y_u^{\varepsilon}$ take the same value for all leaves $\ell$, then $y=y^\star$.
--
--   Items 1–3 are the first claims of Lemma 3.1 and equation (FO) of Lemma 3.4; item 4 is the sufficiency of the first-order condition for this convex problem, used to identify the minimizer of modified trees.
--
--   **Formalization Note** Here $\ell\to r$ is the vertex set of the path from $\ell$ to the root, including $\ell$ and excluding $r$ (`pathVerts`).
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, p.7 Lemma 3.1 and eq. (4); p.8 Lemma 3.4 eq. (FO)

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer

namespace CollectiveTreeExploration.Async.Aux

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- Static theory of the fractional minimizer (Lemma 3.1, first two claims, and the first-order
condition (FO) of Lemma 3.4, p.7–8), together with the converse of (FO): a fractional configuration
that is positive on every leaf and whose leaf sums `∑_{u ∈ ℓ → r} d_u y_u^ε` all coincide is the
minimizer. -/
theorem fracMin_static (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) :
    T.IsFracMinimizer k (T.fracMin k) ∧
    (∀ y : ℕ → ℝ, T.IsFracMinimizer k y → y = T.fracMin k) ∧
    (∀ ℓ ∈ T.leaves, 0 < T.fracMin k ℓ) ∧
    (∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root, T.len u * (T.mass (T.fracMin k) u) ^ eps k =
      T.Phi k (T.fracMin k) / k) ∧
    (∀ y : ℕ → ℝ, T.IsFracConfig k y → (∀ ℓ ∈ T.leaves, 0 < y ℓ) →
      (∃ c : ℝ, ∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root, T.len u * (T.mass y u) ^ eps k = c) →
      y = T.fracMin k) := by sorry

end CollectiveTreeExploration.Async.Aux
