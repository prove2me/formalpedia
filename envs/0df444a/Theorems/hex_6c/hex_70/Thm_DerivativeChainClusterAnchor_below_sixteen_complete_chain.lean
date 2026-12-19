-- Prove2me | Theorems.hex_6c.hex_70.Thm_DerivativeChainClusterAnchor_below_sixteen_complete_chain
-- name    : DerivativeChainClusterAnchor.below_sixteen_complete_chain
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:36:30.194486+00:00
-- url     : https://prove2.me/theorems/6c7082da-2fa5-5586-beba-f802fdb1ac01
-- title:
--   A derivative chain shorter than 4R in degree below sixteen
-- statement:
--   Let $n+1<16$, let $a_0,\dots,a_n\in\mathbb C$ satisfy $|a_i-o|\le R$ with $R\ge0$, and let $p=\prod_i(X-a_i)$.
--
--   **Claim.** There are $z_0,\dots,z_n$ with $z_i$ a root of $p^{(n-i)}$ and
--   $$\sum_{i<n}|z_{i+1}-z_i|\le\sqrt n\,R,$$
--   and this length is strictly less than $4R$ when $R>0$.
-- source:
--   Derivative-chain formalization, Lean module ClusterMain (October 2026).

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainClusterAnchor
end DerivativeChainClusterAnchor
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainPrefixLaws
open DerivativeChainClusterAnchor

theorem DerivativeChainClusterAnchor.below_sixteen_complete_chain (n : ℕ) (a : Fin (n+1) → ℂ) (hn : n+1 < 16)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hsource : ∀ i, ‖a i-o‖ ≤ R) :
    ∃ z : Fin (n+1) → ℂ, DerivativeChainPrivate.IsChain a z ∧
      chainCost z ≤ Real.sqrt (n:ℝ)*R ∧ (0 < R → chainCost z < 4*R) := by sorry
