-- Prove2me | Theorems.hex_d6.hex_6d.Thm_BeyondLowerQuota_theorem_13_slav_jnq
-- name    : BeyondLowerQuota.theorem_13_slav_jnq
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:34.856495+00:00
-- url     : https://prove2.me/theorems/d66d1705-1b0e-520b-a50f-fd86d899c870
-- title:
--   Theorem 13 — every refinement of SLAV satisfies JNQ
-- statement:
--   Let $F$ be a voting rule that is a refinement of SLAV. Then on every instance $(A,k)$ every committee $W\in F(A,k)$ satisfies justified near quota.
--
--   Differences from the source:
--   - encoding: voting rules defined on every instance → `RuleMap` on instances whose finite voter and candidate types lie in `Type`; `IsVotingRule` for nonempty outputs of size at most k; reason: every finite instance is, up to relabelling, such an instance
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Theorem 13, printed p. 14 (PDF p. 15), proof PDF p. 26

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

/-- **Theorem 13** (arXiv:2606.19968v1, printed p. 14, PDF p. 15; proof PDF p. 26). Any refinement
of SLAV satisfies justified near quota: if a voting rule `F` refines SLAV, every committee `F`
selects on every instance satisfies JNQ. -/
theorem theorem_13_slav_jnq (F : RuleMap) (hF : IsVotingRule F) (hRef : Refines F slavRule) :
    ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
      ∀ W ∈ F.apply V C E, E.JNQ W := by sorry

end BeyondLowerQuota
