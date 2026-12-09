-- Prove2me | Theorems.hex_85.hex_b8.Thm_Cycbp_orientQ
-- name    : Cycbp.orientQ
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:29:12.570844+00:00
-- url     : https://prove2.me/theorems/85b8e8e4-4069-53ad-b20e-d7da3b638349
-- title:
--   From any vertex of a $k$-path, the longer side is a path on $L+1$ vertices with $(k-1)/2\le L\le k-1$
-- statement:
--   Let $G$ be a graph on a vertex set $V$ (with decidable equality), let $k\in\mathbb N$, and let $q_0,\dots,q_{k-1}$ be a path on $k$ vertices in $G$ from $a$ to $b$ (distinct vertices, consecutive ones adjacent, $q_0=a$, $q_{k-1}=b$). Let $i_w<k$. Then there exist a natural number $L$ and a sequence $\tilde q_0,\tilde q_1,\dots$ of vertices such that
--
--   1. $\tilde q_0=q_{i_w}$;
--   2. $k\le 2L+1$ and $L+1\le k$;
--   3. $\tilde q_s\tilde q_{s+1}$ is an edge of $G$ for every $s<L$;
--   4. $\tilde q_0,\dots,\tilde q_L$ are pairwise distinct;
--   5. each $\tilde q_s$ with $s\le L$ equals some $q_i$ with $i<k$.
--
--   In other words, $\tilde q_0,\dots,\tilde q_L$ is a path in $G$ on $L+1$ vertices of $Q$ starting at $q_{i_w}$, with $L\ge (k-1)/2$.
--
--   This is part of the paper's 'extraction lemma', which supplies the $k$-path $W$ and the vertex set $M$ used in the proof of the 'close pairs' theorem, a step of the proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_01.hex_09.Def_Cycbp_Extract

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem orientQ {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b) {iw : ℕ} (hiw : iw < k) :
    ∃ (qq : ℕ → V) (L : ℕ), qq 0 = q iw ∧ k ≤ 2 * L + 1 ∧ L + 1 ≤ k ∧
      (∀ s, s < L → G.Adj (qq s) (qq (s + 1))) ∧
      (∀ s₁ s₂, s₁ ≤ L → s₂ ≤ L → qq s₁ = qq s₂ → s₁ = s₂) ∧
      (∀ s, s ≤ L → ∃ i, i < k ∧ qq s = q i) := by sorry

end Cycbp
