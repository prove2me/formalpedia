-- Prove2me | Theorems.hex_b8.hex_e8.Thm_Cycbp_reach_proc
-- name    : Cycbp.reach_proc
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:00:07.518827+00:00
-- url     : https://prove2.me/theorems/b8e82ddf-90f2-517b-b390-e05270f30d7c
-- title:
--   The $C_k$-process never joins two components (Lemma 2.2, first assertion)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $G$ be a graph, finite or infinite, and $k$ a natural number. If $a$ and $b$ are adjacent in $G_i$ for some $i \ge 0$, then there is a walk from $a$ to $b$ in $G$. This is the first assertion of the paper's Lemma 2.2 only. The paper assumes that $k \ge 5$ is odd and that graphs are finite; this statement assumes neither (for $k \le 2$ no pair is ever added).
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 2 (Preliminaries), Lemma 2.2 (Comp), first sentence.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

theorem reach_proc (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by sorry

end Cycbp
