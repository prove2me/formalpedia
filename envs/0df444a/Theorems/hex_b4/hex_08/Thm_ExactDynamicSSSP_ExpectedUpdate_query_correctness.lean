-- Prove2me | Theorems.hex_b4.hex_08.Thm_ExactDynamicSSSP_ExpectedUpdate_query_correctness
-- name    : ExactDynamicSSSP.ExpectedUpdate.query_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:05:33.262935+00:00
-- url     : https://prove2.me/theorems/b40848c4-86ed-58f0-8064-3992d119a682
-- title:
--   Correctness of the maintained tree and of the queries
-- statement:
--   Let $G$ be a weighted digraph on $\{0,\dots,n-1\}$ with nonnegative real arc weights and let $s$ be the source. Call a data-structure state *reachable* for $(G,s)$ if it is obtained by initializing on some graph $G_0$ with source $s$ and then applying an arbitrary finite sequence of insertion, deletion and weight-change requests, the current graph being $G$. Zero weights and ties are allowed.
--
--   **Claim.** There is an absolute constant $K>0$ such that for every reachable state:
--
--   1. the certified parents form a shortest-path tree of $G$ rooted at $s$;
--   2. for every vertex $v$, the distance query returns $d(s,v)$ at work at most $K$;
--   3. if path reporting for $v$ returns a vertex list $\pi$, then $\pi$ is a simple walk from $s$ to $v$ of weight $d(s,v)$ and the work is at most $K|\pi|$;
--   4. if path reporting returns "unreachable", then $d(s,v)=+\infty$ and the work is at most $K$.
--
--   This is the query part of Theorem 6.1: distances are exact, distance queries take $O(1)$ time and path reporting takes $O(|\pi|)$ time for arbitrary nonnegative real weights.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §3.5 p. 5 (queries), Lemmas 4.3 and 4.7 pp. 6–7, Theorem 6.1 p. 8 ("Distance queries take $O(1)$ time and reporting a path $\pi$ takes $O(|\pi|)$ time")

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Correctness of the maintained structure and of the queries (§3.5): in every state reachable
from initialization by any sequence of requests, the certified parents form a shortest-path tree,
a distance query returns the exact distance at constant work, a reported path is a simple
shortest path at work proportional to its length, and an unreachability report is correct. -/
theorem query_correctness :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : WDigraph n) (s : Fin n) (ds : DS n),
      IsReachableState G s ds →
        IsSPT G s ds.par ∧ ∀ v : Fin n,
          (distQuery ds v).1 = G.dist s v ∧ ((distQuery ds v).2 : ℝ) ≤ K ∧
          (∀ l, (pathReport ds v).1 = some l →
            G.IsWalkFrom s v l ∧ l.Nodup ∧ G.walkWeight l = G.dist s v ∧
              ((pathReport ds v).2 : ℝ) ≤ K * l.length) ∧
          ((pathReport ds v).1 = none → G.dist s v = ⊤ ∧ ((pathReport ds v).2 : ℝ) ≤ K) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
