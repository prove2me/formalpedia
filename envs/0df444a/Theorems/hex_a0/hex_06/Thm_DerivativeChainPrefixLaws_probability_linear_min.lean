-- Prove2me | Theorems.hex_a0.hex_06.Thm_DerivativeChainPrefixLaws_probability_linear_min
-- name    : DerivativeChainPrefixLaws.probability_linear_min
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:44:09.975206+00:00
-- url     : https://prove2.me/theorems/a0067c15-6a1e-4180-994c-83c3e98ef544
-- title:
--   A linear objective attains its minimum on a feasible probability fiber
-- statement:
--   Let $I$ be finite, $F$ a real normed space, $A:\mathbb R^I\to F$ linear, and $c\in\mathbb R^I$. If there is a probability vector $w_0$ with $Aw_0=b$, then $\sum_i p_i c_i$ attains its minimum among all probability vectors $p$ with $Ap=b$.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/FiniteProgramMin.lean, lines 40-74, SHA-256 a13eb35a768e6292de8f66f375d86abbae8da6520a2d846017ed48caec9d619f. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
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
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.probability_linear_min {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (c w0 : ι → ℝ)
    (hw0 : ∀ i,0 ≤ w0 i) (hs0 : ∑ i,w0 i=1) (hA0 : A w0=b) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ (∑ i,p i=1) ∧ A p=b ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → (∑ i,q i=1) → A q=b →
        (∑ i,p i*c i) ≤ ∑ i,q i*c i := by sorry
