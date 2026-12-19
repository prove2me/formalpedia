-- Prove2me | Theorems.hex_5f.hex_10.Thm_DerivativeChainContinuation_sixth10_initial_coefficient_bounds
-- name    : DerivativeChainContinuation.sixth10_initial_coefficient_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:58:26.980086+00:00
-- url     : https://prove2.me/theorems/5f108688-24d6-48c4-9c89-c7520a3d07fc
-- title:
--   Sixth10 initial coefficient bounds
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$. Then
--
--   $$
--   \left(\left(\operatorname{sixth10AlphaLower}\!\left(i\right) < \left(\operatorname{sixth10InverseCoefficients}\!\left(i, 0\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(\operatorname{sixth10InverseCoefficients}\!\left(i, 0\right) + \frac{1}{100000000}\right) < \operatorname{sixth10AlphaUpper}\!\left(i\right)\right) \land \left(\left(\operatorname{sixth10SlopeLower}\!\left(i\right) < \left(\left(-\operatorname{sixth10InverseCoefficients}\!\left(i, 1\right)\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(-\operatorname{sixth10InverseCoefficients}\!\left(i, 1\right)\right) + \frac{1}{100000000}\right) < \operatorname{sixth10SlopeUpper}\!\left(i\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth10AlphaLower`, `DerivativeChainContinuation.sixth10AlphaUpper`, `DerivativeChainContinuation.sixth10InverseCoefficients`, `DerivativeChainContinuation.sixth10SlopeLower`, `DerivativeChainContinuation.sixth10SlopeUpper` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficients.lean, lines 4-24, SHA-256 76ea9b64e5429bac840805f9ef82d4443208a37c2588155da379c5d21d3891c7. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_b2.hex_b9.Def_DerivativeChainContinuation_Sixth10GraphCoefficientDefs
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.sixth10_initial_coefficient_bounds (i : Fin 3) :
    sixth10AlphaLower i<sixth10InverseCoefficients i 0-1/100000000 ∧
    sixth10InverseCoefficients i 0+1/100000000<sixth10AlphaUpper i ∧
    sixth10SlopeLower i< -sixth10InverseCoefficients i 1-1/100000000 ∧
    -sixth10InverseCoefficients i 1+1/100000000<sixth10SlopeUpper i := by sorry
