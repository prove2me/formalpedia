-- Prove2me | Theorems.hex_9f.hex_f4.Thm_DerivativeChainPrefixLaws_root_probability_nonstationary_covariance
-- name    : DerivativeChainPrefixLaws.root_probability_nonstationary_covariance
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:20:00.571148+00:00
-- url     : https://prove2.me/theorems/9ff40320-95be-5de7-97df-47013d4d7a40
-- title:
--   Covariance of the inverse-square root law at a critical point
-- statement:
--   **Setting.** Let $P\in\mathbb C[X]$ have positive degree $n$, and let $x$ satisfy $P'(x)=0$, $P(x)\ne0$. Write $m_w$ for the multiplicity of a distinct root $w$, $S=\sum_wm_w/|w-x|^2$, and $\pi_w=\dfrac{m_w/|w-x|^2}{S}$. Let $\Sigma=\sum_w\pi_wv_wv_w^{\mathsf T}$ with $v_w\in\mathbb R^2$ the real vector of $w-x$.
--
--   **Claim.** $S>0$, the $\pi_w$ are nonnegative with $\sum\pi_w=1$ and $\sum\pi_ww=x$, and
--   $$\sum_w\pi_w|w-x|^2=\frac nS,\qquad\det\Sigma=\frac{n^2-\Big|\sum_wm_w\frac{(w-x)^2}{|w-x|^2}\Big|^2}{4S^2}=\frac1{2S^2}\sum_{w,v}m_wm_v\frac{\big((w-x)\times(v-x)\big)^2}{|w-x|^2|v-x|^2},$$
--   where $\times$ is the planar cross product and the last sum is over ordered pairs of distinct-root values.
-- source:
--   Derivative-chain formalization, Lean module ActualInverseSquareCovariance (October 2026).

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
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.root_probability_nonstationary_covariance (P : ℂ[X]) (hP : 0<P.degree)
    (x : ℂ) (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    0 < inverseSquareSum P.roots x ∧
      (∀ w : P.roots.toFinset,0 ≤ DerivativeChain.rootProbability P x w) ∧
      (∑ w : P.roots.toFinset,DerivativeChain.rootProbability P x w)=1 ∧
      (∑ w : P.roots.toFinset,(DerivativeChain.rootProbability P x w:ℂ)*(w:ℂ))=x ∧
      (∑ w : P.roots.toFinset,DerivativeChain.rootProbability P x w*‖(w:ℂ)-x‖^2)=
        (P.natDegree:ℝ)/inverseSquareSum P.roots x ∧
      (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
        ((P.natDegree:ℝ)^2-
          ‖∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℂ)*((w:ℂ)-x)^2/
            ((‖(w:ℂ)-x‖^2:ℝ):ℂ)‖^2)/(4*(inverseSquareSum P.roots x)^2) ∧
      (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
        (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,
          (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
            (((w:ℂ)-x).re*((v:ℂ)-x).im-((w:ℂ)-x).im*((v:ℂ)-x).re)^2/
              (‖(w:ℂ)-x‖^2*‖(v:ℂ)-x‖^2))/(2*(inverseSquareSum P.roots x)^2) := by sorry
