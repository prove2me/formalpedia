-- Prove2me | Theorems.hex_6d.hex_b2.Thm_SubmodGAPRandOrder_subMatching_feasible
-- name    : SubmodGAPRandOrder.subMatching_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:44:36.679014+00:00
-- url     : https://prove2.me/theorems/6db2ffee-582a-56b4-932f-3281df31840f
-- title:
--   SubMatching returns a feasible matching
-- statement:
--   Let $G$ be a bipartite graph with $n$ arriving vertices and $p$ offline vertices. Fix a local fractional matching subroutine with approximation guarantee $\beta$ and any sampling length $t$. If $P$ is the run law and $M(r)$ the output of Algorithm 3, then
--   $$\forall r\in\operatorname{supp}(P),\quad M(r)\text{ is a matching in }G.$$
--
--   This gives the feasibility clause of Theorem 4.1 for every sampling length.
-- source:
--   M. Klimm and M. Knaack, arXiv:2606.22520v1, Algorithm 3 (p. 15) and Theorem 4.1 (p. 14), https://arxiv.org/pdf/2606.22520v1

import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open SubmodGAPRandOrder

theorem SubmodGAPRandOrder.subMatching_feasible {n p : ℕ} (G : MatchingInstance n p) (msub : MatchSubroutine n p) (β : ℝ)
    (hsub : IsMatchApproxSubroutine msub β) (t : ℕ) :
    ∀ r ∈ (matchRunDist G msub t).support, G.IsMatching (alg3Out t r) := by sorry
