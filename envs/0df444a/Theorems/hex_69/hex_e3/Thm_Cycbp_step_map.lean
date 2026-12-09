-- Prove2me | Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
-- name    : Cycbp.step_map
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:30:08.507672+00:00
-- url     : https://prove2.me/theorems/69e32e75-4fd8-5314-8b08-350ee89739e5
-- title:
--   One round of the $C_k$-process commutes with injective relabelling
-- statement:
--   Let $f:V\to W$ be an injective map, $G$ a graph on $V$, $k\in\mathbb N$, and for a graph $H$ on $V$ let $f(H)$ be its image graph on $W$ (edges $f(u)f(v)$ for $uv\in E(H)$). Let $\mathrm{step}_k(H)$ denote one round of the $C_k$-bootstrap process: it adds to $H$ every edge $xy$ with $x\neq y$ such that $H$ has a path on exactly $k$ vertices from $x$ to $y$. Then
--
--   $$\mathrm{step}_k\big(f(G)\big)=f\big(\mathrm{step}_k(G)\big).$$
--
--   This is a support lemma showing that the $C_k$-bootstrap process commutes with embeddings of the vertex set; consequently the running time is invariant under relabelling and under adding isolated vertices, which the Lean proof of Theorem 1.2 uses.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem step_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    step k (G.map f) = (step k G).map f := by sorry

end Cycbp
