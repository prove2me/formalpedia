-- Prove2me | Theorems.hex_b2.hex_f2.Thm_TenChallenges_matching_cover_bounds_uniform
-- name    : TenChallenges.matching_cover_bounds_uniform
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T23:09:42.530262+00:00
-- url     : https://prove2.me/theorems/b2f2a094-a506-5444-8ac5-b3b17ec734a9
-- title:
--   Matching and covering numbers of a finite uniform hypergraph
-- statement:
--   For a finite $r$-uniform hypergraph $H$ with $r>0$, the maximum number $\nu(H)$ of pairwise disjoint edges and the minimum size $\tau(H)$ of a vertex cover satisfy $$\nu(H)\le\tau(H)\le r\nu(H).$$ No partiteness hypothesis is required. This is the baseline matching–cover bound requested in the Ryser mission.
-- source:
--   Prove2Me, Ten Challenges 08: Ryser's hypergraph conjecture, requested basic matching–cover inequalities. https://prove2.me/missions/Ten_Challenges_08%3A_Ryser%27s_hypergraph_conjecture

import Definitions.hex_44.hex_02.Def_TenChallenges_Hypergraph

namespace TenChallenges

theorem matching_cover_bounds_uniform {V : Type*} [DecidableEq V] (H : FinHypergraph V)
    (r : ℕ) (hr : 0 < r) (hunif : H.IsUniform r) :
    H.matchingNumber ≤ H.coverNumber ∧ H.coverNumber ≤ r * H.matchingNumber := by sorry

end TenChallenges
