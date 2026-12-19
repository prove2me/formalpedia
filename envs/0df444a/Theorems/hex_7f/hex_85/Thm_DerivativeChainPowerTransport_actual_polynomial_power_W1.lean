-- Prove2me | Theorems.hex_7f.hex_85.Thm_DerivativeChainPowerTransport_actual_polynomial_power_W1
-- name    : DerivativeChainPowerTransport.actual_polynomial_power_W1
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T05:57:45.590336+00:00
-- url     : https://prove2.me/theorems/7f85c662-cdc1-5d2e-a2df-6203ed40f149
-- title:
--   Exact scaling of the root-to-critical-point Wasserstein distance under powers
-- statement:
--   **Notation.** For polynomials $P,Q$, let $S(P,Q)=\sum_{x}\sum_{y}|x-y|$ over the roots $x$ of $P$ and $y$ of $Q$, with multiplicity. Let $\hat p=p'/\deg p$ be the normalized derivative. $W_1(P,Q)$ is the minimal transport cost for $|x-y|$ between the uniform root distributions of $P$ and $Q$ (with multiplicity).
--
--   **Claim.** For every complex polynomial $p$ of degree $d\ge2$ and every $M\ge1$,
--   $$W_1\big(p^M,\widehat{p^M}\big)=\frac{d-1}{Md-1}\,W_1(p,\hat p).$$
--
--   Repeated roots and nonmonic $p$ are allowed.
-- source:
--   Derivative-chain formalization, Lean module PowerWasserstein (October 2026).

import Mathlib
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_fc.hex_68.Def_DerivativeChainGini_DivisorRootTransport
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainPowerTransport
end DerivativeChainPowerTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor
open DerivativeChainPowerTransport

theorem DerivativeChainPowerTransport.actual_polynomial_power_W1 (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    uniformRootW1 (p^M) (monicDerivative (p^M))=
      (((p.natDegree:ℝ)-1)/((M:ℝ)*p.natDegree-1))*uniformRootW1 p (monicDerivative p) := by sorry
