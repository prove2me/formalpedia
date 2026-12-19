-- Prove2me | Theorems.hex_ba.hex_5f.Thm_ChoresWMMS_gap_vertex_local_sparsity
-- name    : ChoresWMMS.gap_vertex_local_sparsity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:47:04.429945+00:00
-- url     : https://prove2.me/theorems/ba5f7f60-e718-541e-af14-bb572aec1fe9
-- title:
--   Vertices of the assignment LP: $|\mathrm{supp}(x)\cap(I\times J)|\le|I|+|J|$ (pseudoforest)
-- statement:
--   Every block of a basic feasible solution of the assignment LP is sparse (the pseudoforest property).
--
--   Let $n$ agents and $m$ items be given, with costs $v_i(e_j)\in\mathbb R$, budgets $T_i$ and an eligibility relation $\mathcal E$. Let $P$ be the polytope of $x=(x_{ij})$ with
--
--   1. $x_{ij}\ge0$, and $x_{ij}=0$ for $(i,j)\notin\mathcal E$;
--   2. $\sum_i x_{ij}=1$ for every item $j$;
--   3. $\sum_j v_i(e_j)x_{ij}\le T_i$ for every agent $i$.
--
--   If $x$ is an extreme point of $P$, then for **every** set $I$ of agents and **every** set $J$ of items,
--   $$
--   \bigl|\{(i,j)\in I\times J:\ x_{ij}\neq0\}\bigr|\le |I|+|J| .
--   $$
--
--   Read the support of $x$ as a bipartite graph on agents and items. Every subgraph then has at most as many edges as vertices, so each connected component contains at most one cycle: the support graph is a pseudoforest. This is the structural property that the generalized-assignment rounding of [29] (Lenstra–Shmoys–Tardos, Shmoys–Tardos) uses to match split items to distinct agents. Taking $I$ and $J$ to be everything recovers the global bound of $n+m$ nonzeros.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 Proof of Theorem 2, p. 29 (basic feasible solution of the GAP-form LP, rounded by the standard technique of [29]); the pseudoforest structure of vertex supports is Lenstra–Shmoys–Tardos (1990, Math. Programming 46), Lemma 1 and its proof.

import Mathlib

namespace ChoresWMMS

theorem gap_vertex_local_sparsity {n m : ℕ} (v : Fin n → Fin m → ℝ) (T : Fin n → ℝ) (elig : Fin n → Fin m → Prop)
    (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Set.extremePoints ℝ
      {y : Fin n → Fin m → ℝ | (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)}) :
    ∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
      (Finset.univ.filter (fun p : Fin n × Fin m => p.1 ∈ I ∧ p.2 ∈ J ∧ x p.1 p.2 ≠ 0)).card ≤
        I.card + J.card := by sorry

end ChoresWMMS
