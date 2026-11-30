-- Prove2me | Theorems.hex_9e.hex_29.Thm_DerivativeChainExtremal_radial_prefix_centroid_four
-- name    : DerivativeChainExtremal.radial_prefix_centroid_four
-- status  : Proved
-- author  : @labuka
-- created : 2026-10-27T01:12:25.914677+00:00
-- url     : https://prove2.me/theorems/9e299305-71fc-40cb-b4e2-99cfff62c1b3
-- title:
--   Centroid-budget radial exclusion at length four
-- statement:
--   Under the actual-polynomial radial-prefix hypotheses, assume every root of p lies in the closed unit disk and (n+2−m)(1−|centroid(p)|²)≤16. Then p has a complete derivative-root chain starting at its centroid with length at most 4.
-- source:
--   New frozen formal source /Users/amal/.codex/worktrees/prove2me-sync-20261026/derivative-chain-prize/submission_sync/new_formal/extremal/snapshots/radial-prefix-v1/ExtremalCorollaries.lean, lines 8-29, SHA-256 fd8b984a214beded28d95deac44fedea05764273f50fa4c8b175b1e7a68bb270. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Mathematical source checkpoint fde5728a069c8d5ad1bf06094368fcdfaefa5af7: /Users/amal/.codex/worktrees/prove2me-sync-20261026/derivative-chain-prize/submission_sync/platform/new_analytic/analytic_sources/extremal/source_provenance/POSITIVE_GATE.md, SHA-256 bb50241b080580c05ffd35958aa8bef210234efbb7d16944d0ace8a8895c0765; /Users/amal/.codex/worktrees/prove2me-sync-20261026/derivative-chain-prize/submission_sync/platform/new_analytic/analytic_sources/extremal/source_provenance/RESULT.md, SHA-256 41e540e06897511bc15c8d4c580011f42c3d64e65c1169d46028c9bb9d9c9f60.

import Mathlib
import Definitions.hex_51.hex_7e.Def_DerivativeChainContinuation_CenteredSource
import Definitions.hex_98.hex_12.Def_DerivativeChainPrivate_SpokeRows
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterAnchor
end DerivativeChainClusterAnchor
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainExtremal
end DerivativeChainExtremal
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open DerivativeChainExtremal
open Polynomial DerivativeChainPrivate DerivativeChainContinuation

theorem DerivativeChainExtremal.radial_prefix_centroid_four (p : Polynomial ℂ)
    (n m k r : ℕ) (hdegree : p.natDegree=n+1) (q : Polynomial ℝ) (σ C₀ : ℂ)
    (hm : 1 ≤ m) (hmn : m ≤ n+1) (hk : 2 ≤ k) (hr : r < k)
    (hq : q.Splits) (hC : C₀ ≠ 0) (hσ : ‖σ‖=1)
    (hcore : (derivative^[n+1-m] p).comp (C (rootCentroid p)+C σ*X)=C C₀*spokePoly k r q)
    (ha : ∀ w : ℂ, p.eval w=0 → ‖w‖ ≤ 1)
    (hbudget : ((n+1-m+1:ℕ):ℝ)*(1-‖rootCentroid p‖^2) ≤ 16) :
    ∃ z : Fin (n+1) → ℂ,
      (∀ i, (derivative^[n+1-(i.val+1)] p).eval (z i)=0) ∧ z 0=rootCentroid p ∧ chainCost z ≤ 4 := by sorry
