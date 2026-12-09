-- Prove2me | Theorems.hex_93.hex_e7.Thm_Cycbp_chord_step
-- name    : Cycbp.chord_step
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:36:41.779239+00:00
-- url     : https://prove2.me/theorems/93e7108a-faae-537a-b893-9eafef81385f
-- title:
--   On $k$ vertices around a Hamiltonian cycle, a chord $\{j,j+2\}$ produces the chord $\{j+1,j+3\}$ in one round
-- statement:
--   Let $k\ge5$ and let $G$ be a graph on $\{0,1,\dots,k-1\}$ containing the Hamiltonian cycle $0,1,\dots,k-1,0$, i.e. $\{s \bmod k,\ (s+1)\bmod k\}$ is an edge for every $s\in\mathbb N$. Let $j\in\mathbb N$ and suppose $G$ contains the chord $\{j\bmod k,\ (j+2)\bmod k\}$. Let $G_1$ be the graph after one round of the $C_k$-bootstrap process (it adds every pair joined in $G$ by a path on exactly $k$ vertices). Then
--
--   $$\{(j+1)\bmod k,\ (j+3)\bmod k\}\in E(G_1).$$
--
--   This is step (1) of the Lean proof that the $C_k$-process percolates on $k$ vertices around a cycle. It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

section Cycle

variable {k : ℕ}

theorem chord_step (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G) {j : ℕ}
    (hch : Chord (by omega) G j) : Chord (by omega) (step k G) (j + 1) := by sorry

end Cycle

end Cycbp
