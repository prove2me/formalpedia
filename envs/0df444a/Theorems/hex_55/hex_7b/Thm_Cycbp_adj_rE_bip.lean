-- Prove2me | Theorems.hex_55.hex_7b.Thm_Cycbp_adj_rE_bip
-- name    : Cycbp.adj_rE_bip
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:49:00.869197+00:00
-- url     : https://prove2.me/theorems/557b97ed-5bec-5b78-a241-50b054002df2
-- title:
--   Even $k$, bipartite case: opposite-colour pairs are adjacent at time $\lceil\log_{k-1}(2n+k^2-5k)\rceil$
-- statement:
--   Let $k\ge 4$ be even. Let $r_E(n,k)$ (`Cycbp.rE n k`) be the least natural number $\rho$ with $2n+k^2-5k\le (k-1)^\rho$, that is, $r_E(n,k)=\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (the argument $2n+k^2-5k$ is computed in the natural numbers, truncated at $0$; this only matters for $k=4$, $n\le 1$, where $r_E=0$). Here the $C_k$-bootstrap process is the following: from a graph $G$ one round produces the graph $G'$ in which two vertices $x,y$ are adjacent if they are adjacent in $G$, or if $x\neq y$ and $G$ contains a path on exactly $k$ vertices (that is, $k-1$ edges) from $x$ to $y$, so that adding $xy$ closes a copy of $C_k$. Write $G_i$ for the graph after $i$ rounds, with $G_0=G$ (`Cycbp.proc k G i`).
--
--   Then there is $N$ such that for every $n\ge N$ the following holds. Let $G$ be a connected graph on a finite vertex set $V$ with
--
--   $$
--   k+1\le |V|\le n,
--   $$
--
--   and suppose $G$ is not $C_k$-stable, i.e. its running time $\tau_k(G)$, the least $i$ with $G_i=G_{i+1}$, is positive. Let $c:V\to\{\text{true},\text{false}\}$ be a proper $2$-colouring of $G$. Then any two vertices $x,y$ with $c(x)\ne c(y)$ satisfy
--
--   $$
--   xy\in E\bigl(G_{r_E(n,k)}\bigr).
--   $$
--
--   In the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó this is the bipartite branch of the even-$k$ upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$, playing the role of part (ii) of their Theorem 4.2. Together with preservation of bipartiteness (no same-colour pair is ever joined) it shows that a connected bipartite graph has stabilised by time $r_E(n,k)$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

theorem adj_rE_bip (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ∀ (c : G.Coloring Bool) (x y : V), c x ≠ c y → (proc k G (rE n k)).Adj x y := by sorry

end Cycbp
