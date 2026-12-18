-- Prove2me | Theorems.hex_52.hex_1f.Thm_BeyondLowerQuota_slav_refinement_app_near_quota
-- name    : BeyondLowerQuota.slav_refinement_app_near_quota
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:36:41.612649+00:00
-- url     : https://prove2.me/theorems/521f581b-73be-5875-8a15-95525af44159
-- title:
--   Refinements of SLAV satisfy apportionment near quota
-- statement:
--   Let $F$ be a set-valued map from instances to committees that refines Sainte-Laguë-AV (SLAV, the Thiele rule with weights $(1,\tfrac13,\tfrac15,\dots)$), i.e. $F(\mathbf A,k)\subseteq \mathrm{SLAV}(\mathbf A,k)$ for every instance. Then $F$ satisfies apportionment near quota: on every apportionment instance and for every committee $W\in F(\mathbf A,k)$ there are no two parties $P_i,P_j$ with
--
--   $$\bigl|q(P_i)-(a_i-1)\bigr|<\bigl|q(P_i)-a_i\bigr|\quad\text{and}\quad \bigl|q(P_j)-(a_j+1)\bigr|<\bigl|q(P_j)-a_j\bigr|,$$
--
--   where $a_\ell=a_\ell(W)$ and $q(P_\ell)=k|P_\ell|/n$.
--
--   This is the "if" direction of Theorem 14; in the paper it follows from Theorem 13 (refinements of SLAV satisfy JNQ) and Proposition 12 (JNQ coincides with near quota on apportionment instances).
-- source:
--   A. Baychkov, M. Lackner, J. Maly, O. Nardi, J. Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, printed pp. 14–15 (Proposition 12, Theorem 13, first paragraph of the proof of Theorem 14)

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment

namespace BeyondLowerQuota

/-- Every refinement of SLAV satisfies apportionment near quota (the "if" direction of
Theorem 14, arXiv:2606.19968v1, via Proposition 12 and Theorem 13). -/
theorem slav_refinement_app_near_quota (F : RuleMap) (hF : Refines F slavRule) :
    SatisfiesAppNearQuota F := by sorry

end BeyondLowerQuota
