-- Prove2me | Theorems.hex_d5.hex_c8.Thm_BeyondLowerQuota_theorem_14_refines_of_app_near_quota
-- name    : BeyondLowerQuota.theorem_14_refines_of_app_near_quota
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:38:04.419901+00:00
-- url     : https://prove2.me/theorems/d5c8f08b-fb33-596a-90fe-2a78e5cc61f0
-- title:
--   Theorem 14, only if: near quota forces a refinement of SLAV
-- statement:
--   Let $\mathbf w=(w_1,w_2,\dots)$ be a sequence of weight functions (zero weights allowed) of finite positive length or of length $\infty$, and let $F_{\mathbf w}$ be the corresponding composite Thiele rule with all ties kept. If $F_{\mathbf w}$ satisfies apportionment near quota, then $F_{\mathbf w}$ is a refinement of Sainte-Laguë-AV:
--
--   $$F_{\mathbf w}(\mathbf A,k)\subseteq \mathrm{SLAV}(\mathbf A,k)\quad\text{for every instance }(\mathbf A,k),$$
--
--   where SLAV is the simple Thiele rule with weights $w(s)=1/(2s-1)$.
--
--   This is the "only if" direction of Theorem 14, the characterization of SLAV among composite Thiele rules.
-- source:
--   A. Baychkov, M. Lackner, J. Maly, O. Nardi, J. Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, printed pp. 14–15, Theorem 14 and its proof (second direction)

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment

namespace BeyondLowerQuota

/-- The "only if" direction of Theorem 14 (arXiv:2606.19968v1): a composite Thiele rule
satisfying apportionment near quota is a refinement of SLAV. -/
theorem theorem_14_refines_of_app_near_quota (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w)
    (h : SatisfiesAppNearQuota (compositeThieleRule len w)) :
    Refines (compositeThieleRule len w) slavRule := by sorry

end BeyondLowerQuota
