-- Prove2me | Theorems.hex_59.hex_23.Thm_BeyondLowerQuota_observation_11_near_quota_half
-- name    : BeyondLowerQuota.observation_11_near_quota_half
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:47.291775+00:00
-- url     : https://prove2.me/theorems/592309b2-4bcd-5d9c-890c-5f7c041f540c
-- title:
--   Observation 11 — near quota as a half-unit condition
-- statement:
--   Let $(A,k)$ be an apportionment instance and $W\subseteq C$. Then $W$ satisfies apportionment near quota if and only if there are no two parties $P_i$ and $P_j$ with $a_i(W)-q(P_i)>\tfrac12$ and $q(P_j)-a_j(W)>\tfrac12$.
--
--   Differences from the source:
--   - generalization: an outcome W of an apportionment rule (|W| = k) → every W ⊆ C; reason: the proof (PDF p. 22) argues for an arbitrary committee and uses no size bound; it specializes to outcomes of size k
--   - encoding: parties P_ℓ and seats a_ℓ(W) → party i = voters with ballot A_i, seats sat W i, quantified over voters i; reason: every party is the party of each of its members; the same family of conditions
--   - encoding: two parties P_i and P_j → two voters i, j (their parties need not differ); reason: for one party both inequalities cannot hold together, on either side of the equivalence
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Observation 11, printed p. 13 (PDF p. 14), proof PDF p. 26

import Mathlib
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Observation 11** (arXiv:2606.19968v1, printed p. 13, PDF p. 14; proof PDF p. 26). An outcome
`W` in an apportionment instance satisfies apportionment near quota if and only if there are no two
parties `P_i` and `P_j` such that `a_i(W) − q(P_i) > 1/2` and `q(P_j) − a_j(W) > 1/2`. -/
theorem observation_11_near_quota_half (E : Election V C) (hE : E.IsApportionment)
    (W : Finset C) :
    E.AppNearQuota W ↔
      ¬ ∃ i j : V, (1 / 2 : ℝ) < (E.sat W i : ℝ) - E.quota (E.party i) ∧
        (1 / 2 : ℝ) < E.quota (E.party j) - (E.sat W j : ℝ) := by sorry

end BeyondLowerQuota
