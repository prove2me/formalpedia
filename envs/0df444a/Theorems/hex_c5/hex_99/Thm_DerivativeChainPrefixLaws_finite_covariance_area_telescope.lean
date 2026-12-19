-- Prove2me | Theorems.hex_c5.hex_99.Thm_DerivativeChainPrefixLaws_finite_covariance_area_telescope
-- name    : DerivativeChainPrefixLaws.finite_covariance_area_telescope
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:31.587344+00:00
-- url     : https://prove2.me/theorems/c599de46-c985-4036-b50f-208877ec0d0d
-- title:
--   A finite determinant-area budget for positive covariance increments
-- statement:
--   Let $S_k$ be real two-by-two matrices with $S_0=0$. For each $k<n$, suppose $G_{k,i}$ is positive semidefinite for $i=0,\ldots,k$ and
--
--   $$S_{k+1}-S_k=\frac1{k+1}\sum_{i=0}^kG_{k,i}.$$
--
--   Writing $A(M)=\sqrt{\det M}$ for positive semidefinite $M$, one has
--
--   $$\sum_{k=0}^{n-1}\frac1{k+1}\sum_{i=0}^k A(G_{k,i})\le A(S_n).$$
--
--   The case $n=0$ is included. This is a matrix-area telescope, not a Euclidean chain-length estimate.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/CovarianceTelescope.lean, lines 12-34, SHA-256 be12690850de13fe0cc91d92efc1c73e2b76acff74817de6913cc2a0123f65d1. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.finite_covariance_area_telescope
    (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (G : (k : ℕ) → Fin (k+1) → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (hG : ∀ k<n,∀ i,(G k i).PosSemidef) (hS0 : S 0=0)
    (hstep : ∀ k<n,S (k+1)-S k=∑ i,(k+1:ℝ)⁻¹ • G k i) :
    (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*matrixArea (G k i)) ≤ matrixArea (S n) := by sorry
