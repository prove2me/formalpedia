-- Prove2me | Theorems.hex_cf.hex_a1.Thm_Cycbp_cycle_path_ends
-- name    : Cycbp.cycle_path_ends
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:02:46.165764+00:00
-- url     : https://prove2.me/theorems/cfa1c813-8a6b-5c98-a9d8-9a464045e337
-- title:
--   A Hamiltonian path of $C_k$ has adjacent endpoints
-- statement:
--   Let $k \ge 3$ and let $C_k$ be the cycle on the vertex set $\{0, 1, \dots, k-1\}$, written in Lean as the graph $J(k,1)$ (`Cycbp.Jg k 1`, the cycle $0,1,\dots,k-1,0$ with the chord $\{0,1\}$, which is already a cycle edge). Here a *path function* (`Cycbp.IsPathFn`) of $G$ on $m$ vertices from $x$ to $y$ is a map $f:\mathbb N\to V$ with $m \ge 1$, $f(0) = x$, $f(m-1) = y$, $f(t)$ adjacent to $f(t+1)$ in $G$ for all $t + 1 < m$, and $f(0),\dots,f(m-1)$ pairwise distinct; in other words, $f(0), f(1), \dots, f(m-1)$ lists the vertices of a simple path from $x$ to $y$.
--
--   Let $a, b$ be vertices and let $f$ be a path function of $C_k$ on $k$ vertices from $a$ to $b$; that is, $f(0), \dots, f(k-1)$ is a Hamiltonian path of the cycle from $a$ to $b$. Then
--
--   $$
--   a \text{ and } b \text{ are adjacent in } C_k .
--   $$
--
--   Consequently, no new edge is ever added to $C_k$ by the $C_k$-process. This lemma is used in the analysis of graphs on exactly $k$ vertices (when every edge after the first round lies on a Hamiltonian cycle, that graph is stable), which gives the bound $\tau_k(G) \le (k+1)/2$ used in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cycle_path_ends (hk3 : 3 ≤ k) {f : ℕ → Fin k} {a b : Fin k}
    (hf : IsPathFn (Jg k 1) k f a b) : (Jg k 1).Adj a b := by sorry

end Cycbp
