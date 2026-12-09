-- Prove2me | Theorems.hex_5d.hex_48.Thm_Cycbp_comp_lift
-- name    : Cycbp.comp_lift
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:35:02.118425+00:00
-- url     : https://prove2.me/theorems/5d482787-59cd-5b4b-997c-1725ca8ad357
-- title:
--   The process on a union of components is contained in the process on the induced subgraph
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$, let $k$ be a natural number, and consider the $C_k$-bootstrap process (`Cycbp.proc`): starting from $G_0 = G$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ of distinct vertices that are joined in $G_i$ by a simple path on exactly $k$ vertices (so that the new edge completes a copy of the cycle $C_k$). Write $G_i$ for the graph after $i$ rounds.
--
--   Let $S \subseteq V$ be closed under reachability in $G$: whenever $a \in S$ and $b$ is reachable from $a$ in $G$, also $b \in S$. Let $G[S]$ be the subgraph of $G$ induced on $S$ (vertices $S$, edges those of $G$ with both ends in $S$), and $(G[S])_i$ the graph after $i$ rounds of the $C_k$-process started from $G[S]$. Then for every $i$ and all $a, b \in S$,
--
--   $$
--   ab \in E(G_i) \implies ab \in E\bigl((G[S])_i\bigr).
--   $$
--
--   This lets one study the process componentwise. It is used in the upper bound for odd $k$, where a component with exactly $k$ vertices is handled by the bound for graphs on $k$ vertices. That upper bound, part of the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó, shows that every graph on $n$ vertices stabilises by round $\max((k+1)/2, r(n,k))$ with $r(n,k) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

theorem comp_lift (G : SimpleGraph V) (S : V → Prop) (hS : ∀ a b, S a → G.Reachable a b → S b) :
    ∀ i (a b : Subtype S), (proc k G i).Adj a b →
      (proc k (G.comap (Function.Embedding.subtype S)) i).Adj a b := by sorry

end Cycbp
