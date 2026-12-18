-- Prove2me | Theorems.hex_b9.hex_2e.Thm_BeyondLowerQuota_theorem_6_composite_thiele_upper_quota
-- name    : BeyondLowerQuota.theorem_6_composite_thiele_upper_quota
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:00.669858+00:00
-- url     : https://prove2.me/theorems/b92e150a-7ef5-50b7-9d11-13cf8d799711
-- title:
--   Theorem 6 — a composite Thiele rule satisfies apportionment upper quota iff it refines Adams-AV
-- statement:
--   Let $\boldsymbol w=(w_1,w_2,\dots)$ be any sequence of weight functions of finite positive length or of length $\infty$, and $F_{\boldsymbol w}$ the composite Thiele rule (set-valued: all ties are kept). Then $F_{\boldsymbol w}$ satisfies apportionment upper quota (on every apportionment instance every selected committee $W$ gives every party $P_\ell$ at most $\lceil q(P_\ell)\rceil$ seats) if and only if $F_{\boldsymbol w}$ is a refinement of Adams-AV ($F_{\boldsymbol w}(A,k)\subseteq\text{Adams-AV}(A,k)$ for every instance).
--
--   Differences from the source:
--   - encoding: a sequence (w_1, w_2, …) of weight functions of length ℓ ∈ ℕ_{>0} ∪ {∞} → len : ℕ∞ with 0 < len and w : ℕ → ℕ → ℝ, the paper's w_j being w (j−1); only the first len functions are used; reason: the same sequences; finite and infinite lengths are both covered
--   - encoding: voting rules defined on every instance → `RuleMap` on instances whose finite voter and candidate types lie in `Type`; `IsVotingRule` for nonempty outputs of size at most k; reason: every finite instance is, up to relabelling, such an instance
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Theorem 6, printed p. 10 (PDF p. 11), proof Appendix A, PDF pp. 22–25

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment

namespace BeyondLowerQuota

/-- **Theorem 6** (arXiv:2606.19968v1, printed p. 10, PDF p. 11; proof Appendix A, PDF pp. 22–25).
A composite Thiele rule satisfies apportionment upper quota if and only if it is a refinement of
Adams-AV. Here the composite Thiele rule is given by any sequence `𝒘 = (w_1, w_2, …)` of weight
functions of finite positive length or of length `∞`, with all ties kept (the rule is set-valued),
and refinement means `F_𝒘(A, k) ⊆ Adams-AV(A, k)` for every instance. -/
theorem theorem_6_composite_thiele_upper_quota (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w) :
    SatisfiesAppUpperQuota (compositeThieleRule len w) ↔
      Refines (compositeThieleRule len w) adamsAVRule := by sorry

end BeyondLowerQuota
