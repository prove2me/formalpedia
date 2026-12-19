-- Prove2me | Theorems.hex_59.hex_31.Thm_DerivativeChainPrefixLaws_bellmanValue_dual
-- name    : DerivativeChainPrefixLaws.bellmanValue_dual
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:19.092408+00:00
-- url     : https://prove2.me/theorems/59316bf9-b7a6-493a-8a5b-460988a6e3bb
-- title:
--   The balanced-history Bellman value has an attaining affine minorant
-- statement:
--   For complex root slots $a_0,\ldots,a_n$ and any real $K$, let $c$ be their uniform centroid and put $f_i=L(a_i)^2-K|a_i-c|^2$, where $L$ is the imported infimum of actual endpoint-history costs. Let $B$ be the infimum of $\sum_i w_i f_i$ over nonnegative probability weights with barycentre $c$. There are real $\alpha,\beta$ such that
--   $$B+\alpha\Re(a_i-c)+\beta\Im(a_i-c)\le f_i\quad\text{for every }i.$$
--   Moreover, any affine minorant of this form with constant term $\tau$ satisfies $\tau\le B$.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/BalancedDuality.lean, lines 87-112, SHA-256 cc206a1da806af21141425c124aafeb54049fd5dd55da8a2fad4999eb8da74c6. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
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
open DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.bellmanValue_dual (n : ℕ) (a : Fin (n+1) → ℂ) (K : ℝ) :
    ∃ α β : ℝ,
      (∀ i,bellmanValue a K+α*(a i-complexCentroid a).re+β*(a i-complexCentroid a).im ≤
        (complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2) ∧
      ∀ τ α' β' : ℝ,
        (∀ i,τ+α'*(a i-complexCentroid a).re+β'*(a i-complexCentroid a).im ≤
          (complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2) → τ ≤ bellmanValue a K := by sorry
