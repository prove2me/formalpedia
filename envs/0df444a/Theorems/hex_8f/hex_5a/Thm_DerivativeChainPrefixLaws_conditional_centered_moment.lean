-- Prove2me | Theorems.hex_8f.hex_5a.Thm_DerivativeChainPrefixLaws_conditional_centered_moment
-- name    : DerivativeChainPrefixLaws.conditional_centered_moment
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:30.782425+00:00
-- url     : https://prove2.me/theorems/8f5a572d-c53a-4945-a358-9b496a55bbd8
-- title:
--   Finite centered second moments split at the weighted mean
-- statement:
--   Let $J$ be finite, let $K_j\in\mathbb R$ and $y_j,x,u\in\mathbb C$, and suppose $\sum_jK_j=1$ and $\sum_jK_jy_j=x$. Identify complex numbers with column vectors in $\mathbb R^2$, and set $M(K,y;u)=\sum_jK_j(y_j-u)(y_j-u)^T$. Then
--
--   $$M(K,y;u)=(x-u)(x-u)^T+M(K,y;x).$$
--
--   The weights are allowed to be signed; no nonnegativity or probability assumption is added. This is an algebraic centered-moment identity.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/ConditionalCovariance.lean, lines 50-72, SHA-256 bd95a5c89932fc1be2c46615ce63470d8ab2bc95fe14447d56cd3446d6f159d7. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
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
open Matrix
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.conditional_centered_moment {κ : Type*} [Fintype κ]
    (K : κ → ℝ) (y : κ → ℂ) (x u : ℂ)
    (hs : ∑ j,K j=1) (hm : ∑ j,(K j:ℂ)*y j=x) :
    centeredMomentMatrix K y u=
      vecMulVec (planarVector (x-u)) (planarVector (x-u))+centeredMomentMatrix K y x := by sorry
