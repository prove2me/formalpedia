-- Prove2me | Theorems.hex_7d.hex_30.Thm_Cycbp_step_top_of_square
-- name    : Cycbp.step_top_of_square
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:36:55.495982+00:00
-- url     : https://prove2.me/theorems/7d30a63b-01b6-5d4e-a03a-0ad8b7076420
-- title:
--   On $k$ vertices, the square of the Hamiltonian cycle becomes complete in one round
-- statement:
--   Let $k\ge5$ and let $G$ be a graph on $\{0,1,\dots,k-1\}$ containing the Hamiltonian cycle $0,1,\dots,k-1,0$ and all chords $\{s,s+2\}$, i.e. for every $s\in\mathbb N$ both $\{s\bmod k,(s+1)\bmod k\}$ and $\{s\bmod k,(s+2)\bmod k\}$ are edges of $G$ ($G$ contains the square of the cycle). Let $G_1$ be the graph after one round of the $C_k$-bootstrap process (it adds every pair joined in $G$ by a path on exactly $k$ vertices). Then
--
--   $$G_1=K_k,$$
--
--   the complete graph on $\{0,\dots,k-1\}$.
--
--   This is step (2) of the Lean proof that the $C_k$-process percolates on $k$ vertices around a cycle. It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

section Cycle

variable {k : ℕ}

theorem step_top_of_square (hk5 : 5 ≤ k) {G : SimpleGraph (Fin k)} (hc : Cyc (by omega) G)
    (hsq : ∀ s, Chord (by omega) G s) : step k G = ⊤ := by sorry

end Cycle

end Cycbp
