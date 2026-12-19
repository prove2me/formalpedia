-- Prove2me | Theorems.hex_90.hex_57.Thm_DerivativeChainContinuation_sixth9_initial_coefficient_bounds
-- name    : DerivativeChainContinuation.sixth9_initial_coefficient_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:55:19.159141+00:00
-- url     : https://prove2.me/theorems/9057d08c-b709-41f4-a7bd-cc7606229e53
-- title:
--   Sixth9 initial coefficient bounds
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$. Then
--
--   $$
--   \left(\left(\operatorname{sixth9AlphaLower}\!\left(i\right) < \left(\operatorname{sixth9InverseCoefficients}\!\left(i, 0\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(\operatorname{sixth9InverseCoefficients}\!\left(i, 0\right) + \frac{1}{100000000}\right) < \operatorname{sixth9AlphaUpper}\!\left(i\right)\right) \land \left(\left(\operatorname{sixth9SlopeLower}\!\left(i\right) < \left(\left(-\operatorname{sixth9InverseCoefficients}\!\left(i, 1\right)\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(-\operatorname{sixth9InverseCoefficients}\!\left(i, 1\right)\right) + \frac{1}{100000000}\right) < \operatorname{sixth9SlopeUpper}\!\left(i\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9AlphaLower`, `DerivativeChainContinuation.sixth9AlphaUpper`, `DerivativeChainContinuation.sixth9InverseCoefficients`, `DerivativeChainContinuation.sixth9SlopeLower`, `DerivativeChainContinuation.sixth9SlopeUpper` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficients.lean, lines 7-27, SHA-256 4956cca5c8e54793f56ba30857ea5feb526bee82e9d6965d40dca6e47f149feb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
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

theorem DerivativeChainContinuation.sixth9_initial_coefficient_bounds (i : Fin 3) :
    sixth9AlphaLower i<sixth9InverseCoefficients i 0-1/100000000 ∧
    sixth9InverseCoefficients i 0+1/100000000<sixth9AlphaUpper i ∧
    sixth9SlopeLower i< -sixth9InverseCoefficients i 1-1/100000000 ∧
    -sixth9InverseCoefficients i 1+1/100000000<sixth9SlopeUpper i := by sorry
