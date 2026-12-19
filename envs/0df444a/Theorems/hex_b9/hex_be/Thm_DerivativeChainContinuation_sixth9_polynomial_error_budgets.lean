-- Prove2me | Theorems.hex_b9.hex_be.Thm_DerivativeChainContinuation_sixth9_polynomial_error_budgets
-- name    : DerivativeChainContinuation.sixth9_polynomial_error_budgets
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:55:07.499357+00:00
-- url     : https://prove2.me/theorems/b9be4fc5-d00b-4aaa-b23a-563795f2fcf1
-- title:
--   Sixth9 polynomial error budgets
-- statement:
--   The finite sum below is indexed by $k=0,\ldots,28$ (Lean `Fin 29`). For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$. Then
--
--   $$
--   \left(\sum_{k\in \mathsf{univ}} \left(\left(\left|\operatorname{sixth9InverseCoefficients}\!\left(i, \left(\left(\left(k+1\right)+1\right)+1\right)\right)\right| \, \left(\left(2 \, k\right) + 3\right)\right) \, \left(\frac{5}{3}\right)^{\left(k + 1\right)}\right) \le \operatorname{sixth9PolynomialDelta}\!\left(i\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9InverseCoefficients`, `DerivativeChainContinuation.sixth9PolynomialDelta` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphNumericBudgets.lean, lines 7-31, SHA-256 481e513e853a62ab72107a7addd558244637aac7ccf5a60d08149ab759e7f8b2. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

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

theorem DerivativeChainContinuation.sixth9_polynomial_error_budgets (i : Fin 3) :
    (∑ k : Fin 29,|sixth9InverseCoefficients i k.succ.succ.succ| *
      ((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤ sixth9PolynomialDelta i := by sorry
