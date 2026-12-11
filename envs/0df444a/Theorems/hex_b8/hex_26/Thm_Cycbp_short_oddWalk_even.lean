-- Prove2me | Theorems.hex_b8.hex_26.Thm_Cycbp_short_oddWalk_even
-- name    : Cycbp.short_oddWalk_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:09:49.480937+00:00
-- url     : https://prove2.me/theorems/b826c64c-1796-5a29-9471-33923b297cca
-- title:
--   Pairs with a short odd walk
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even and $G$ a connected graph on at least $k + 1$ vertices that contains a path on $k$ vertices. Let $x \ne y$ be joined by a walk with an odd number of edges, fewer than $4(k-1)^2$. Then $xy$ is an edge of $G_{k/2+1}$.
-- source:
--   No published source: this is a new result. Statement 13 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem short_oddWalk_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    (hlen : w.length < 4 * (k - 1) ^ 2) : (proc k G (k / 2 + 1)).Adj x y := by sorry

end Cycbp
