-- Prove2me | Theorems.hex_bb.hex_60.Thm_DerivativeChainClusterAnchor_all_source_cluster_chain
-- name    : DerivativeChainClusterAnchor.all_source_cluster_chain
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:35:26.551867+00:00
-- url     : https://prove2.me/theorems/bb60fc58-1e2c-5c6c-804a-fcadbc41c067
-- title:
--   Derivative chain length when all roots lie in one disk
-- statement:
--   Let $a_0,\dots,a_n\in\mathbb C$ satisfy $|a_i-c|\le\varepsilon$, and let $p=\prod_i(X-a_i)$.
--
--   **Claim.** There are $z_0,\dots,z_n$ with $z_i$ a root of $p^{(n-i)}$ and
--   $$\sum_{i<n}|z_{i+1}-z_i|\le\sqrt n\,\varepsilon .$$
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

theorem DerivativeChainClusterAnchor.all_source_cluster_chain (n : ℕ) (a : Fin (n+1) → ℂ) (c : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hsource : ∀ i, ‖a i-c‖ ≤ ε) :
    ∃ z : Fin (n+1) → ℂ, DerivativeChainPrivate.IsChain a z ∧ chainCost z ≤ Real.sqrt (n:ℝ)*ε := by sorry
