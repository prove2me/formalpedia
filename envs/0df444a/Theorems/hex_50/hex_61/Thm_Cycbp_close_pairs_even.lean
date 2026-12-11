-- Prove2me | Theorems.hex_50.hex_61.Thm_Cycbp_close_pairs_even
-- name    : Cycbp.close_pairs_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:09:24.381233+00:00
-- url     : https://prove2.me/theorems/5061dfc7-66ae-5bf5-8324-73d9a6eb20d0
-- title:
--   Close pairs in trees
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even and $T$ a finite tree with at least $k + 1$ vertices that contains a path on $k$ vertices. If $x$ and $y$ are joined in $T$ by a path with an odd number of edges, fewer than $k - 1$, then $xy$ is an edge of $T_\kappa$, where $\kappa = \max(\lfloor k/4 \rfloor + 2,\ \lceil \lfloor k/4 \rfloor / 2 \rceil + 3)$.
-- source:
--   No published source: this is a new result. Statement 10 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem close_pairs_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn T k R a b) {x y : V} (p : T.Walk x y) (hp : p.IsPath) (hodd : Odd p.length)
    (hlen : p.length < k - 1) :
    (proc k T (max (k / 4 + 2) ((k / 4 + 1) / 2 + 3))).Adj x y := by sorry

end Cycbp
