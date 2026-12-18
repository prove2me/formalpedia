-- Prove2me | Theorems.hex_ab.hex_5e.Thm_BeyondLowerQuota_adams_av_refinement_app_upper_quota
-- name    : BeyondLowerQuota.adams_av_refinement_app_upper_quota
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:36:41.601722+00:00
-- url     : https://prove2.me/theorems/ab5eb6c0-208c-53a4-8de3-93fc5c9e1aac
-- title:
--   Refinements of Adams-AV satisfy apportionment upper quota
-- statement:
--   Let $F$ be a set-valued map from instances to committees that refines Adams-AV, i.e. $F(\mathbf A,k)\subseteq \text{Adams-AV}(\mathbf A,k)$ for every instance $(\mathbf A,k)$. Then $F$ satisfies apportionment upper quota: on every apportionment instance (any two ballots are equal or disjoint, and every ballot has exactly $k$ candidates), every committee $W\in F(\mathbf A,k)$ and every party $P_\ell$ satisfy
--
--   $$a_\ell(W)\le \lceil q(P_\ell)\rceil,\qquad q(P_\ell)=\frac{k\,|P_\ell|}{n},$$
--
--   where $a_\ell(W)=|A_i\cap W|$ for any voter $i\in P_\ell$.
--
--   This is the "if" direction of Theorem 6. In the paper it is obtained from Theorem 5 (refinements of Adams-AV satisfy JUQ) and Proposition 3 (JUQ coincides with upper quota on apportionment instances).
-- source:
--   A. Baychkov, M. Lackner, J. Maly, O. Nardi, J. Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, printed pp. 8–10 (Proposition 3, Theorem 5) and Appendix A p. 21 (first sentence of the proof of Theorem 6)

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment

namespace BeyondLowerQuota

/-- Every refinement of Adams-AV satisfies apportionment upper quota (the "if" direction of
Theorem 6, arXiv:2606.19968v1, via Proposition 3 and Theorem 5). -/
theorem adams_av_refinement_app_upper_quota (F : RuleMap) (hF : Refines F adamsAVRule) :
    SatisfiesAppUpperQuota F := by sorry

end BeyondLowerQuota
