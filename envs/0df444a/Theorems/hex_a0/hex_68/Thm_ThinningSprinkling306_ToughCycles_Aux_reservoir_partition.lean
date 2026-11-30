-- Prove2me | Theorems.hex_a0.hex_68.Thm_ThinningSprinkling306_ToughCycles_Aux_reservoir_partition
-- name    : ThinningSprinkling306.ToughCycles.Aux.reservoir_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:05.992395+00:00
-- url     : https://prove2.me/theorems/a068c41b-ade6-4e22-9d72-269ca359ca1c
-- title:
--   Random reservoir partition for almost spanning cycles
-- statement:
--   Let $n_j\to\infty$, let $G_j$ be graphs on $n_j$ vertices and $t_j$ reals such that $G_j$ is eventually $t_j$-tough and
--
--   $$\frac{t_j}{(\log n_j)^3}\longrightarrow+\infty .$$
--
--   Then for every $\delta>0$, for all sufficiently large $j$ there are an integer $k\ge2$ with $(3/4)^{k-1}n_j<2$ and pairwise disjoint vertex sets $V_0,V_1,\dots,V_k$ of $G_j$ such that
--
--   1. $|V_0|\ge(1-\delta)n_j$;
--   2. for every $i\ge1$, the induced graph $G_j[V_i]$ is $1$-tough;
--   3. for every $i\ge1$ and every independent set $I\subseteq V_0$ of $G_j$, $|N_{G_j}(I)\cap V_i|\ge2|I|$.
--
--   In the source such a partition is obtained with probability $1-o(1)$ by assigning each vertex independently to $V_0$ (probability $1-\varepsilon$) or to one of $V_1,\dots,V_k$ (probability $\varepsilon/k$ each), with $k\approx\log_{3/4}(1/n)+1$, using Theorem 1.2 for item 2 and Chernoff bounds with a union bound for items 1 and 3.
--
--   **Formalization Note** Toughness of $G_j[V_i]$ is `ToughOn (G j) (V i) 1`; the neighbourhood in item 3 is the set of $w\in V_i$ adjacent to some vertex of $I$.
-- source:
--   Christoph, Hunter, Sudakov, Thinning and Sprinkling (STOC 2027 #306), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/306.pdf, Section 5.1, proof of Theorem 1.6 (events $A_i$, $B_{I,i}$, $C$), printed p. 12

import Definitions.hex_46.hex_26.Def_ThinningSprinkling306_ToughCycles_Paths

open Filter

namespace ThinningSprinkling306.ToughCycles.Aux

open Classical in
/-- Proof of Theorem 1.6 (printed p. 12): the random partition V₀, …, V_k has, eventually,
1-tough reservoirs, the Hall-type expansion property for independent sets, and a large V₀. -/
theorem reservoir_partition (n : ℕ → ℕ)
    (G : (j : ℕ) → SimpleGraph (Fin (n j))) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hG : ∀ᶠ j in atTop, Tough (G j) (t j))
    (ht : Tendsto (fun j => t j / (Real.log (n j : ℝ)) ^ 3) atTop atTop) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ k : ℕ, 2 ≤ k ∧
      (1 - 1 / 4 : ℝ) ^ (k - 1) * (n j : ℝ) < 2 ∧
      ∃ V : Fin (k + 1) → Finset (Fin (n j)),
        (∀ i i', i ≠ i' → Disjoint (V i) (V i')) ∧
        (1 - δ) * (n j : ℝ) ≤ ((V 0).card : ℝ) ∧
        (∀ i : Fin (k + 1), i ≠ 0 → ToughOn (G j) (V i) 1) ∧
        (∀ i : Fin (k + 1), i ≠ 0 → ∀ I : Finset (Fin (n j)), I ⊆ V 0 →
          (∀ u ∈ I, ∀ v ∈ I, ¬ (G j).Adj u v) →
          2 * I.card ≤ ((V i).filter fun w => ∃ u ∈ I, (G j).Adj u w).card) := by
  sorry

end ThinningSprinkling306.ToughCycles.Aux
