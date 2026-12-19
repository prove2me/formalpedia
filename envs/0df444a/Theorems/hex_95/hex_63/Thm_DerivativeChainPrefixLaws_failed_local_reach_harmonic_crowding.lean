-- Prove2me | Theorems.hex_95.hex_63.Thm_DerivativeChainPrefixLaws_failed_local_reach_harmonic_crowding
-- name    : DerivativeChainPrefixLaws.failed_local_reach_harmonic_crowding
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:13:54.168122+00:00
-- url     : https://prove2.me/theorems/9563678f-41a1-5b71-96b5-3b71acb1113f
-- title:
--   Failure of the local reach condition forces harmonic crowding of roots
-- statement:
--   Let $P\in\mathbb C[X]$ have positive degree $n$, and let $P'(x)=0$, $P(x)\ne0$. Let $L(x)$ be the supremum of $\sum p_y|y-x|^2/\sum p_y|y-x|$ over probability weights $p$ on the distinct roots $y$ of $P$ with $\sum p_yy=x$ and nonzero denominator. Let
--   $$h(x)=\sum_{P(y)=0}\frac1{|y-x|},$$
--   counted with multiplicity.
--
--   **Claim.** Let $A\in\mathbb R$ and $K>1$. If $2A\le(K-1)L(x)$ fails, then $A>0$ and
--   $$h(x)>\frac{(K-1)\,n}{2A}.$$
-- source:
--   Derivative-chain formalization, Lean module LocalInverseReach (October 2026).

import Mathlib
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
set_option autoImplicit false
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.failed_local_reach_harmonic_crowding (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) (A K : ℝ) (hK : 1<K)
    (hfail : ¬2*A ≤ (K-1)*localReach (fun w : P.roots.toFinset => (w:ℂ)) x) :
    0<A ∧ (K-1)*(P.natDegree:ℝ)<2*A*(P.roots.map (fun y => ‖y-x‖⁻¹)).sum ∧
      (K-1)*(P.natDegree:ℝ)/(2*A)<(P.roots.map (fun y => ‖y-x‖⁻¹)).sum := by sorry
