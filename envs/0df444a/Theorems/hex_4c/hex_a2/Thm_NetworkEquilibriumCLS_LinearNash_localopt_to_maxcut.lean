-- Prove2me | Theorems.hex_4c.hex_a2.Thm_NetworkEquilibriumCLS_LinearNash_localopt_to_maxcut
-- name    : NetworkEquilibriumCLS.LinearNash.localopt_to_maxcut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:12.271703+00:00
-- url     : https://prove2.me/theorems/4ca2ca1b-15ba-4427-86ca-cf89147e7ac5
-- title:
--   LocalOpt reduces to Local Max-Cut (PLS-hardness of Max-Cut/Flip)
-- statement:
--   There is a polynomial-time search reduction from **LocalOpt** to **Local Max-Cut**.
--
--   LocalOpt is the problem: given Boolean circuits $p,g:[2^n]\to[2^n]$, find $v$ with $p(g(v))\ge p(v)$. Local Max-Cut is the problem: given nonnegative integer edge weights $w_{ij}$ on $n$ vertices, find a cut $b$ such that no single vertex flip increases the cut weight.
--
--   The reduction consists of a polynomial-time map $x\mapsto f(x)$ from LocalOpt instances to weighted graphs, together with a polynomial-time decoder. The decoder sends every locally maximal cut of $f(x)$ to a solution of $x$.
--
--   Since LocalOpt is PLS-complete, this is the PLS-hardness of Max-Cut/Flip proved by Schäffer and Yannakakis.
--
--   **Formalization Note** Search reductions are the platform's `SearchReduces`: the instance map and the decoder are polynomial time on Cook's one-tape machines, and the decoder reads the original instance and the answer as a tagged pair.
-- source:
--   Schäffer and Yannakakis, Simple Local Search Problems that are Hard to Solve, SIAM J. Comput. 20(1), 56–87 (1991), https://doi.org/10.1137/0220004, Corollary 5.12, Max-Cut clause (p.83), hardness half (via Theorem 5.11 and the reductions of §5)

import Mathlib
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

namespace NetworkEquilibriumCLS.LinearNash

theorem localopt_to_maxcut : SearchReduces ConstrSOSP.LocalOpt maxcutSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
