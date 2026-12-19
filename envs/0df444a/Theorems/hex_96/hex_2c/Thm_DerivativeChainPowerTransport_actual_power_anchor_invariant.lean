-- Prove2me | Theorems.hex_96.hex_2c.Thm_DerivativeChainPowerTransport_actual_power_anchor_invariant
-- name    : DerivativeChainPowerTransport.actual_power_anchor_invariant
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T05:54:27.843101+00:00
-- url     : https://prove2.me/theorems/962ccf5b-c90d-5307-a1be-5a022981e940
-- title:
--   The root anchor is invariant under polynomial powers
-- statement:
--   **Notation.** For polynomials $P,Q$, let $S(P,Q)=\sum_{x}\sum_{y}|x-y|$ over the roots $x$ of $P$ and $y$ of $Q$, with multiplicity. Let $\hat p=p'/\deg p$ be the normalized derivative. Put $A(p)=\dfrac{S(p,p)-S(p,\hat p)}{\deg p}$.
--
--   **Claim.** For every complex polynomial $p$ of degree at least $2$ and every $M\ge1$,
--   $$A(p^M)=A(p).$$
-- source:
--   Derivative-chain formalization, Lean module PowerDivisorInvariance (October 2026).

import Mathlib
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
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

theorem DerivativeChainPowerTransport.actual_power_anchor_invariant (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (M : ℕ) (hM : 1 ≤ M) :
    rootAnchor (p^M) (monicDerivative (p^M))=rootAnchor p (monicDerivative p) := by sorry
