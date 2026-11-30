-- Prove2me | Theorems.hex_ad.hex_84.Thm_TestingEstimation_Dense_Main_card_edge
-- name    : TestingEstimation.Dense.Main.card_edge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:52:26.124655+00:00
-- url     : https://prove2.me/theorems/ad84d111-caa3-4b81-a5f6-78529c8a2794
-- title:
--   Number of unordered vertex pairs of $[m]$
-- statement:
--   For every natural number $m$, the set of increasing pairs $(i,j)$ with $0\le i<j<m$, which represents the unordered pairs of distinct vertices of a graph on $m$ vertices exactly once, has
--
--   $$\#\{(i,j): i<j\} = \binom m2.$$
--
--   This is used to count the edge queries made by reading the whole subgraph induced on a sampled vertex set (proof of Theorem 2, query complexity).
-- source:
--   Paper: Carenini, Kushnir, Seth, Shapira, Testing Implies Distance Estimation with Polynomial Loss (STOC 2027 submission #583), proof of Theorem 2, pp. 16-17 (The algorithm; Correctness for n > N_0; Query complexity).

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace TestingEstimation.Dense.Main

theorem card_edge (m : ℕ) : Fintype.card (Edge m) = m.choose 2 := by sorry

end TestingEstimation.Dense.Main
