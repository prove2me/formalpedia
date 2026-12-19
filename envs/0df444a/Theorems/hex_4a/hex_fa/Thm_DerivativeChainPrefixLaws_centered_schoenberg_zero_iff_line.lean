-- Prove2me | Theorems.hex_4a.hex_fa.Thm_DerivativeChainPrefixLaws_centered_schoenberg_zero_iff_line
-- name    : DerivativeChainPrefixLaws.centered_schoenberg_zero_iff_line
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:39:19.814986+00:00
-- url     : https://prove2.me/theorems/4afa1e7e-3f7b-57f2-a19b-4c5e61e55bf1
-- title:
--   Equality in the centered Schoenberg inequality characterizes collinear roots
-- statement:
--   Let $a_0,\dots,a_n\in\mathbb C$ have centroid $\bar a$ and let $q=\prod_i(X-(a_i-\bar a))$, of degree $N=n+1$. For a polynomial $f$ let $V(f)$ be the average of $|w|^2$ over its roots with multiplicity, with $V(f)=0$ in degree $0$.
--
--   **Claim.**
--   $$\max(N-2,0)\,V(q)=(N-1)\,V(q')\iff\text{all }a_i\text{ lie on a common line.}$$
-- source:
--   Derivative-chain formalization, Lean module CenteredDeficitCollinearity (October 2026).

import Mathlib
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_b3.hex_94.Def_DerivativeChainContinuation_RealTransportComplete
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.centered_schoenberg_zero_iff_line (n : ℕ) (a : Fin (n+1) → ℂ) :
    schoenbergDeficit (∏ i,(X-C (a i-complexCentroid a)))=0 ↔ OnComplexLine a := by sorry
