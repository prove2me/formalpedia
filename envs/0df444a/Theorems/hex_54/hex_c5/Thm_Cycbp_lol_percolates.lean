-- Prove2me | Theorems.hex_54.hex_c5.Thm_Cycbp_lol_percolates
-- name    : Cycbp.lol_percolates
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:37:03.081002+00:00
-- url     : https://prove2.me/theorems/54c5ba5f-2c8b-5cc7-a06d-ce9576d4db9c
-- title:
--   The $C_k$-process on the lollipop $L_k$ is complete after $k+1$ rounds
-- statement:
--   Let $k\ge 5$ and let $L_k$ (the *lollipop*) be the graph on vertex set $\{0,1,\dots,k-1\}$ whose edges are $\{i,i+1\}$ for $0\le i\le k-2$ together with the chord $\{0,2\}$. Consider the $C_k$-bootstrap process $G_0=L_k$, where $G_{i+1}$ adds to $G_i$ every pair $xy$, $x\neq y$, joined in $G_i$ by a path on exactly $k$ vertices. Then
--
--   $$G_{k+1}=K_k,$$
--
--   the complete graph on $\{0,\dots,k-1\}$; in particular $L_k$ percolates.
--
--   It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_percolates {k : ℕ} (hk5 : 5 ≤ k) : proc k (lollipop k) (k + 1) = ⊤ := by sorry

end Cycbp
