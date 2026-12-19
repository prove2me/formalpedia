-- Prove2me | Theorems.hex_67.hex_e5.Thm_DerivativeChainPhaseLock_large_gain_sixteen_actual_extension
-- name    : DerivativeChainPhaseLock.large_gain_sixteen_actual_extension
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:42.678007+00:00
-- url     : https://prove2.me/theorems/67e5b699-7252-4d4c-8a97-8cd89a30d93b
-- title:
--   Large variance gain preserves a sixteen-variance history budget
-- statement:
--   Let $P=\prod_i(X-a_i)$ have degree $n+2$, and let $P'=(n+2)\prod_j(X-b_j)$. Let $L$ be a finite probability law on complete actual derivative-root histories for the child list $b$, all starting at $u$, whose endpoint mean is $u$. Write $V$ for its endpoint variance and $E$ for its mean squared total path length. Extend endpoints using the registered root-probability kernel $\alpha$, and write $W$ for the resulting parent endpoint variance. If $E\le16V$ and either $W=0$ or $\sqrt{V/W}\le15/17$, then there is an extended balanced history law $M$ with weights $w_i\alpha_{ij}$ and paths formed by appending the parent root $a_j$, satisfying
--
--   $$\operatorname{Var}(M)=W,\qquad \mathbb E_M[\operatorname{length}^2]\le16W,\qquad B_a(16)\le0.$$
--
--   Here $B_a(16)$ is the infimum, over nonnegative endpoint weights of total mass one and mean equal to the source centroid, of the weighted squared minimal endpoint-history cost minus sixteen times endpoint variance. The gain and incoming-history hypotheses are essential; this does not construct such laws for arbitrary towers.
-- source:
--   New frozen formal source submission_sync/new_formal/phase_lock/LargeGainExtension.lean, lines 72-86, SHA-256 fd3407307002bd45fdc27149f8c60aaaab527aaff6727633bf63c293b1cdf083. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_77.hex_bd.Def_DerivativeChainAnalytic_BarycentricExtension
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_74.hex_dc.Def_DerivativeChainAnalytic_RootProbabilityExtension
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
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
open Polynomial DerivativeChainPrivate DerivativeChainFiniteHistory DerivativeChainPrefixLaws
universe v
open DerivativeChainPhaseLock

theorem DerivativeChainPhaseLock.large_gain_sixteen_actual_extension {n : ℕ} (a : Fin (n+2) → ℂ)
    (b : Fin (n+1) → ℂ) (u : ℂ) {κ : Type v} [Fintype κ]
    (hderiv : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (L : FiniteBalancedHistoryLaw b u κ)
    (hchild : L.meanSquareCost ≤ 16*L.endpointVariance)
    (hgain : parentVariance a L (rootKernel a L)=0 ∨
      Real.sqrt (L.endpointVariance/parentVariance a L (rootKernel a L)) ≤ 15/17) :
    ∃ M : FiniteBalancedHistoryLaw a u (κ × (fromRoots a).roots.toFinset),
      (∀ ij,M.weights ij=L.weights ij.1*rootKernel a L ij.1 ij.2) ∧
      (∀ ij,M.paths ij=Fin.snoc (L.paths ij.1) (ij.2:ℂ)) ∧
      M.endpointVariance=parentVariance a L (rootKernel a L) ∧
      M.meanSquareCost ≤ 16*M.endpointVariance ∧ bellmanValue a 16 ≤ 0 := by sorry
