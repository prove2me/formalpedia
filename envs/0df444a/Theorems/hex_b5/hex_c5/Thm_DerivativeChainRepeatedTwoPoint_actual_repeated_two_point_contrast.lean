-- Prove2me | Theorems.hex_b5.hex_c5.Thm_DerivativeChainRepeatedTwoPoint_actual_repeated_two_point_contrast
-- name    : DerivativeChainRepeatedTwoPoint.actual_repeated_two_point_contrast
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:03:50.279803+00:00
-- url     : https://prove2.me/theorems/b5c55d0f-6ff3-5242-93af-dc24abb6d947
-- title:
--   Bounded prefix value against a linearly growing coefficient majorant
-- statement:
--   A *derivative chain* for $b=(b_0,\dots,b_m)$ is a sequence $z_0,\dots,z_m$ with $z_i$ a root of the $(m-i)$-th derivative of $\prod_j(X-b_j)$. Its length is $\sum_i|z_{i+1}-z_i|$, and $E_b(v)$ is the least length of a chain ending at $v=z_m$. Weights $w$ on a row $b$ are *balanced at $u$* if $w_i\ge0$, $\sum w_i=1$ and $\sum w_ib_i=u$.
--
--   Let $p=(X^2-1)^{2k}$ with $k\ge1$, of degree $D=4k$. For its root list $a$, whose centroid is $0$, put $V(w)=\sum w_i|a_i|^2$ and $C(w)=\sum w_iE_a(a_i)^2$. Let $\rho_m=\big(|[X^{D-m}]p|/\binom Dm\big)^{1/m}$.
--
--   **Claim.** There is a complete uniform derivative tower of $p$ such that
--
--   1. $\inf_w\,(C(w)-V(w))=0$ and $\inf_{V(w)>0}C(w)/V(w)=1$ over weights $w$ balanced at $0$;
--   2. $\sum_iE_a(a_i)^2=\sum_i|a_i|^2$;
--   3. the infimum over rows $m$ and balanced weights $w$ on row $m$ of $\sqrt{\sum w_iE_{r_m}(r_{m,i})^2}+\sqrt{(D-1-m)(1-\sum w_i|r_{m,i}|^2)}$ equals $1$;
--   4. nevertheless $\rho_D+2\sum_{m=2}^{D-1}\rho_m\ge1+D/8$.
--
--   So this coefficient bound can grow linearly while the chain quantities stay equal to $1$.
-- source:
--   Derivative-chain formalization, Lean module RepeatedContrast (October 2026).

import Mathlib
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_7d.hex_72.Def_DerivativeChainAnalytic_RepeatedTwoPointStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate
namespace DerivativeChainRepeatedTwoPoint
end DerivativeChainRepeatedTwoPoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
open DerivativeChainRepeatedTwoPoint

theorem DerivativeChainRepeatedTwoPoint.actual_repeated_two_point_contrast (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (a : Fin (n+1) → ℂ) (r : ComplexRootRows),
      n+1=4*k ∧ fromRoots a=repeatedPolynomial k ∧ r n=a ∧
      (∀ j<n,UniformPolynomialStep r j) ∧
      bellmanValue a 1=0 ∧ kappa a=1 ∧
      uniformComplexTransportRatio a=1 ∧ usefulPrefixValue r n 0 1=1 ∧
      1+((n+1:ℕ):ℝ)/8 ≤ coefficientMajorant (fromRoots a) := by sorry
