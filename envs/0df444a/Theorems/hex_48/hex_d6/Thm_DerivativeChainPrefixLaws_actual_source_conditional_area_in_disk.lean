-- Prove2me | Theorems.hex_48.hex_d6.Thm_DerivativeChainPrefixLaws_actual_source_conditional_area_in_disk
-- name    : DerivativeChainPrefixLaws.actual_source_conditional_area_in_disk
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:26.9002+00:00
-- url     : https://prove2.me/theorems/48d6bbfb-ff81-471a-9935-2cd3b4cd6457
-- title:
--   A disk budget for mean conditional covariance area
-- statement:
--   Let $a_0,\ldots,a_n$ be complex root slots, including multiplicities, in the disk $|z-o|\le R$, where $R\ge0$, and let $c$ be their uniform centroid. There exist rows $r_k$ with $k+1$ slots and top row $r_n=a$, satisfying every ordinary derivative step, together with nonnegative kernels $K_k$ whose rows sum to one, whose barycentres are the child roots, and which transport the uniform child law to the uniform parent law. Write $C_{k,i}$ for the corresponding conditional covariance matrix and $A(C)=\sqrt{\det C}$ for its area. These choices satisfy
--   $$\sum_{k=0}^{n-1}\frac1{k+1}\sum_{i=0}^{k}A(C_{k,i})\le\frac{R^2-|c-o|^2}{2}.$$
--   Zero radius and repeated root slots are included.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/CovarianceDiskBudget.lean, lines 71-82, SHA-256 bcbf8424a2fee28f1f144356a4589683b80f9798764142eda70145ec5ede219d. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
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

theorem DerivativeChainPrefixLaws.actual_source_conditional_area_in_disk (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*
        matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i)) ≤
      (R^2-‖complexCentroid a-o‖^2)/2 := by sorry
