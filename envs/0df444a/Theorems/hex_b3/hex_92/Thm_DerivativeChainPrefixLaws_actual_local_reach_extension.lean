-- Prove2me | Theorems.hex_b3.hex_92.Thm_DerivativeChainPrefixLaws_actual_local_reach_extension
-- name    : DerivativeChainPrefixLaws.actual_local_reach_extension
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:00:01.193009+00:00
-- url     : https://prove2.me/theorems/b39265c0-8438-5549-ac56-05eb7d676ff1
-- title:
--   Extending a derivative chain by one step under a local reach condition
-- statement:
--   A *derivative chain* for $b=(b_0,\dots,b_m)$ is a sequence $z_0,\dots,z_m$ with $z_i$ a root of the $(m-i)$-th derivative of $\prod_j(X-b_j)$. Its length is $\sum_i|z_{i+1}-z_i|$, and $E_b(v)$ is the least length of a chain ending at $v=z_m$. Weights $w$ on a row $b$ are *balanced at $u$* if $w_i\ge0$, $\sum w_i=1$ and $\sum w_ib_i=u$.
--
--   Let $a$ list the $n+2$ roots of a monic polynomial $P$ and $b$ the roots of $P'/(n+2)$, with multiplicity. Let $Y$ be the set of distinct roots of $P$. The local reach $L(x)$ is the supremum of $\sum p_y|y-x|^2/\sum p_y|y-x|$ over weights $p$ on $Y$ balanced at $x$ with nonzero denominator, with $L(x)=0$ if there are none.
--
--   **Claim.** Let $z$ be a derivative chain for $b$ with length $\ell$ and last point $x$, let $u\in\mathbb C$ and $K>1$, and suppose $2\ell\le(K-1)L(x)$. Then there are weights $p$ on $Y$ balanced at $x$, nonzero on at most three roots, such that appending any $y\in Y$ to $z$ gives a chain for $a$, and
--   $$\sum_{y\in Y}p_y\Big((\ell+|y-x|)^2-K|y-u|^2\Big)\le\ell^2-K|x-u|^2 .$$
-- source:
--   Derivative-chain formalization, Lean module LocalReachActual (October 2026).

import Mathlib
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPhaseLock
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_local_reach_extension {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hder : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+1) → ℂ) (hz : IsChain b z) (u : ℂ) (K : ℝ) (hK : 1<K)
    (hreach : 2*chainCost z ≤ (K-1)*localReach (fun j : (fromRoots a).roots.toFinset => (j:ℂ)) (z (Fin.last n))) :
    ∃ p : (fromRoots a).roots.toFinset → ℝ,
      BalancedWeights (fun j : (fromRoots a).roots.toFinset => (j:ℂ)) (z (Fin.last n)) p ∧
      Fintype.card {j : (fromRoots a).roots.toFinset // p j ≠ 0} ≤ 3 ∧
      (∀ j : (fromRoots a).roots.toFinset,IsChain a (Fin.snoc z (j:ℂ))) ∧
      (∑ j : (fromRoots a).roots.toFinset,p j*((chainCost (Fin.snoc z (j:ℂ)))^2-K*‖(j:ℂ)-u‖^2)) ≤
        (chainCost z)^2-K*‖z (Fin.last n)-u‖^2 := by sorry
