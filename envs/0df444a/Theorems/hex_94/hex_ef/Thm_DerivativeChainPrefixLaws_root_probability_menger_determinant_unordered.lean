-- Prove2me | Theorems.hex_94.hex_ef.Thm_DerivativeChainPrefixLaws_root_probability_menger_determinant_unordered
-- name    : DerivativeChainPrefixLaws.root_probability_menger_determinant_unordered
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:18:20.654782+00:00
-- url     : https://prove2.me/theorems/94ef1a1f-b6ed-557c-8a80-2aba87114d1f
-- title:
--   Menger curvature formula for the inverse-square root covariance
-- statement:
--   **Setting.** Let $P\in\mathbb C[X]$ have positive degree $n$, and let $x$ satisfy $P'(x)=0$, $P(x)\ne0$. Write $m_w$ for the multiplicity of a distinct root $w$, $S=\sum_wm_w/|w-x|^2$, and $\pi_w=\dfrac{m_w/|w-x|^2}{S}$. Let $\Sigma=\sum_w\pi_wv_wv_w^{\mathsf T}$ with $v_w\in\mathbb R^2$ the real vector of $w-x$.
--
--   Let $\mathrm c(x,w,v)=\dfrac{2\,|(w-x)\times(v-x)|}{|w-x|\,|v-x|\,|w-v|}$ be the Menger curvature, and fix any linear order on the distinct roots.
--
--   **Claim.**
--   $$\det\Sigma=\frac1{4S^2}\sum_{w<v}m_wm_v\;\mathrm c(x,w,v)^2\,|w-v|^2 .$$
-- source:
--   Derivative-chain formalization, Lean module UnorderedRootCurvature (October 2026).

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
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

theorem DerivativeChainPrefixLaws.root_probability_menger_determinant_unordered (P : ℂ[X]) [LinearOrder P.roots.toFinset]
    (hP : 0<P.degree) (x : ℂ) (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
      (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,if w < v then
        (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
          (mengerCurvature x (w:ℂ) (v:ℂ))^2*‖(w:ℂ)-(v:ℂ)‖^2 else 0)/(4*(inverseSquareSum P.roots x)^2) := by sorry
