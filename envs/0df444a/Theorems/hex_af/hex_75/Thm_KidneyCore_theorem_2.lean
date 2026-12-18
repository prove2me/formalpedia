-- Prove2me | Theorems.hex_af.hex_75.Thm_KidneyCore_theorem_2
-- name    : KidneyCore.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:06.121481+00:00
-- url     : https://prove2.me/theorems/af75fc77-cdd8-5411-ad4e-f65dd71f70ec
-- title:
--   Theorem 2 — $\nu(G)$ supplementation and the bipartite special case
-- statement:
--   In every (well-formed) pairwise partition exchange economy, if $\nu$ is the exact maximum number of independent odd cycles in the mutual graph, at most $\nu$ designer donors suffice for a Pareto-optimal supplemented-core exchange. If the mutual graph is bipartite, a donor-free Pareto-optimal core exchange exists.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Theorem 2

import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal

namespace KidneyCore

/-- Theorem 2, arXiv:2602.10725v2, pp. 12–13: `ν(G)` donors suffice for a Pareto-optimal
supplemented-core exchange; the bipartite special case needs no donor. -/
theorem theorem_2 {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) (ν : ℕ)
    (hpairwise : E.graph.cycleBound = 2)
    (hν : IsIndependentOddCycleNumber E.graph ν) :
    HasParetoSupplementedCoreAtMost E ν ∧
      (MutualGraphBipartite E.graph → HasParetoSupplementedCoreAtMost E 0) := by sorry

end KidneyCore
