-- Prove2me | Theorems.hex_b7.hex_f6.Thm_DerivativeChainContinuation_sixth11_initial_coefficient_bounds
-- name    : DerivativeChainContinuation.sixth11_initial_coefficient_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:03:02.266622+00:00
-- url     : https://prove2.me/theorems/b7f6457f-237e-4aaa-a5f6-8b41ce091305
-- title:
--   Sixth11 initial coefficient bounds
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$. Then
--
--   $$
--   \left(\left(\operatorname{sixth11AlphaLower}\!\left(i\right) < \left(\operatorname{sixth11InverseCoefficients}\!\left(i, 0\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(\operatorname{sixth11InverseCoefficients}\!\left(i, 0\right) + \frac{1}{100000000}\right) < \operatorname{sixth11AlphaUpper}\!\left(i\right)\right) \land \left(\left(\operatorname{sixth11SlopeLower}\!\left(i\right) < \left(\left(-\operatorname{sixth11InverseCoefficients}\!\left(i, 1\right)\right) - \frac{1}{100000000}\right)\right) \land \left(\left(\left(-\operatorname{sixth11InverseCoefficients}\!\left(i, 1\right)\right) + \frac{1}{100000000}\right) < \operatorname{sixth11SlopeUpper}\!\left(i\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth11AlphaLower`, `DerivativeChainContinuation.sixth11AlphaUpper`, `DerivativeChainContinuation.sixth11InverseCoefficients`, `DerivativeChainContinuation.sixth11SlopeLower`, `DerivativeChainContinuation.sixth11SlopeUpper` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficients.lean, lines 4-24, SHA-256 99538dadece7ac8999cca75220d67c2dbc703b0e89a39279f62c962a47f48b56. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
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

theorem DerivativeChainContinuation.sixth11_initial_coefficient_bounds (i : Fin 3) :
    sixth11AlphaLower i<sixth11InverseCoefficients i 0-1/100000000 ∧
    sixth11InverseCoefficients i 0+1/100000000<sixth11AlphaUpper i ∧
    sixth11SlopeLower i< -sixth11InverseCoefficients i 1-1/100000000 ∧
    -sixth11InverseCoefficients i 1+1/100000000<sixth11SlopeUpper i := by sorry
