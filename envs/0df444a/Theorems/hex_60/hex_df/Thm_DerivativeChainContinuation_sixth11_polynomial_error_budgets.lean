-- Prove2me | Theorems.hex_60.hex_df.Thm_DerivativeChainContinuation_sixth11_polynomial_error_budgets
-- name    : DerivativeChainContinuation.sixth11_polynomial_error_budgets
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:02:09.373762+00:00
-- url     : https://prove2.me/theorems/60df13bd-f36a-4b1c-84e5-f89fa88b235f
-- title:
--   Sixth11 polynomial error budgets
-- statement:
--   The finite sum below is indexed by $k=0,\ldots,21$ (Lean `Fin 22`). For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$. Then
--
--   $$
--   \left(\sum_{k\in \mathsf{univ}} \left(\left(\left|\operatorname{sixth11InverseCoefficients}\!\left(i, \left(\left(\left(k+1\right)+1\right)+1\right)\right)\right| \, \left(\left(2 \, k\right) + 3\right)\right) \, \left(\frac{5}{3}\right)^{\left(k + 1\right)}\right) \le \operatorname{sixth11PolynomialDelta}\!\left(i\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth11InverseCoefficients`, `DerivativeChainContinuation.sixth11PolynomialDelta` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphNumericBudgets.lean, lines 8-32, SHA-256 06c31ac2b22bdb2bb012c3b28b3615e18471853ade027a9c90697eb76c9fdb6b. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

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

theorem DerivativeChainContinuation.sixth11_polynomial_error_budgets (i : Fin 3) :
    (∑ k : Fin 22,|sixth11InverseCoefficients i k.succ.succ.succ| *
      ((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤ sixth11PolynomialDelta i := by sorry
