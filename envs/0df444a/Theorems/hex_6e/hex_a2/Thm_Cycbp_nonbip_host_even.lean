-- Prove2me | Theorems.hex_6e.hex_a2.Thm_Cycbp_nonbip_host_even
-- name    : Cycbp.nonbip_host_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:09:56.731416+00:00
-- url     : https://prove2.me/theorems/6ea2b0f1-8f60-5ec8-92a8-bfc5ec6c296c
-- title:
--   Non-bipartite connected graphs
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Here $r(n,k)$ is the least natural number $\rho$ with $2n + k^2 - 5k \le (k-1)^{\rho}$, that is $\lceil \log_{k-1}(2n + k^2 - 5k) \rceil$. Let $k \ge 6$ be even and $G$ a connected graph that is not bipartite, contains a path on $k$ vertices, and has at least $k + 1$ and at most $n$ vertices. Then $G_I$ is complete for every $I \ge \max(k/2 + 1,\ r(n,k))$.
-- source:
--   No published source: this is a new result. Statement 14 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem nonbip_host_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) (hnb : ¬ G.Colorable 2) {n : ℕ} (hn : Fintype.card V ≤ n) {I : ℕ}
    (hI : max (k / 2 + 1) (rE n k) ≤ I) : proc k G I = ⊤ := by sorry

end Cycbp
