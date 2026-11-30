-- Prove2me | Theorems.hex_c6.hex_a6.Thm_TriFreeEst247_Aux_tester_from_removal
-- name    : TriFreeEst247.Aux.tester_from_removal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:12:55.697576+00:00
-- url     : https://prove2.me/theorems/c6a67fef-328e-52c8-a814-ab7ad8e96d89
-- title:
--   A removal bound $R$ yields a tester with at most $6R$ queries
-- statement:
--   Let $\varepsilon>0$ and let $R\ge1$ be a removal bound for $\varepsilon$: every $n$-vertex graph at distance at least $\varepsilon$ from triangle-freeness has at least $n^3/R$ triangles. Then the testing complexity satisfies
--
--   $$
--   T_\triangle(\varepsilon)\le 6R.
--   $$
--
--   The tester samples $\lceil R\rceil$ independent uniformly random ordered vertex triples, queries the three pairs of each, and rejects exactly when it sees a triangle. It never rejects a triangle-free graph, and a far graph contains a triangle in a single random triple with probability at least $6/R$.
--
--   This is the lower half of Proposition 2.6.
-- source:
--   Shapira–Kushnir, Triangle-Freeness: Estimation Is as Easy as Testing (STOC 2027 #247), Proposition 2.6 (lower bound c T ≤ R), pp.14–15.

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open scoped ENNReal

namespace TriFreeEst247.Aux
open TriFreeEst247.Main

theorem tester_from_removal (ε R : ℝ) (hε : 0 < ε) (hR : isRemovalBound ε R) :
    (testingComplexity ε).toENNReal ≤ ENNReal.ofReal (6 * R) := by sorry

end TriFreeEst247.Aux
