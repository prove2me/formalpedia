-- Prove2me | Theorems.hex_99.hex_3e.Thm_DerivativeChainPrefixLaws_uniform_tower_conditional_area
-- name    : DerivativeChainPrefixLaws.uniform_tower_conditional_area
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:33.734751+00:00
-- url     : https://prove2.me/theorems/993e3316-7036-4a83-987b-8599160f14a6
-- title:
--   Actual uniform root towers admit a conditional covariance-area budget
-- statement:
--   Let row $r_k$ contain $k+1$ complex root slots, and suppose that for every $k<n$ its monic polynomial is the normalized derivative of the polynomial for row $r_{k+1}$. There are nonnegative kernels $K_k(i,j)$ with row sums one, barycenters $\sum_jK_k(i,j)r_{k+1,j}=r_{k,i}$, and uniform marginal relation
--
--   $$\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}.$$
--
--   Let $G_{k,i}=\sum_jK_k(i,j)(r_{k+1,j}-r_{k,i})(r_{k+1,j}-r_{k,i})^T$ after identifying complex numbers with planar vectors. Let $S_n$ be the uniform centered second-moment matrix of the final row about $r_{0,0}$. Then
--
--   $$\sum_{k=0}^{n-1}\frac1{k+1}\sum_i\sqrt{\det G_{k,i}}\le\sqrt{\det S_n}.$$
--
--   This includes $n=0$, singular covariance and repeated root slots. It controls covariance area and does not assert a short Euclidean history.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/CovarianceTelescope.lean, lines 36-66, SHA-256 be12690850de13fe0cc91d92efc1c73e2b76acff74817de6913cc2a0123f65d1. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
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

theorem DerivativeChainPrefixLaws.uniform_tower_conditional_area (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) :
    ∃ K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ,
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*
        matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i)) ≤
      matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) (r n) (r 0 0)) := by sorry
