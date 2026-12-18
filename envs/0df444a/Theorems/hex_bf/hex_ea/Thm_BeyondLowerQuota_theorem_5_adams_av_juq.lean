-- Prove2me | Theorems.hex_bf.hex_ea.Thm_BeyondLowerQuota_theorem_5_adams_av_juq
-- name    : BeyondLowerQuota.theorem_5_adams_av_juq
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:48.334063+00:00
-- url     : https://prove2.me/theorems/bfea3bb0-71c3-5281-8c7f-c658254cd771
-- title:
--   Theorem 5 — every refinement of Adams-AV satisfies JUQ
-- statement:
--   Let $F$ be a voting rule that is a refinement of Adams-AV. Then on every instance $(A,k)$ every committee $W\in F(A,k)$ satisfies justified upper quota.
--
--   Differences from the source:
--   - encoding: voting rules defined on every instance → `RuleMap` on instances whose finite voter and candidate types lie in `Type`; `IsVotingRule` for nonempty outputs of size at most k; reason: every finite instance is, up to relabelling, such an instance
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Theorem 5, printed p. 8 (PDF p. 9)

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

/-- **Theorem 5** (arXiv:2606.19968v1, printed p. 8, PDF p. 9). Any refinement of Adams-AV
satisfies justified upper quota: if a voting rule `F` refines Adams-AV, every committee `F`
selects on every instance satisfies JUQ. -/
theorem theorem_5_adams_av_juq (F : RuleMap) (hF : IsVotingRule F)
    (hRef : Refines F adamsAVRule) :
    ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
      ∀ W ∈ F.apply V C E, E.JUQ W := by sorry

end BeyondLowerQuota
