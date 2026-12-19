-- Prove2me | Theorems.hex_66.hex_fb.Thm_DerivativeChainPrivate_analytic_error_coordinate_bounds
-- name    : DerivativeChainPrivate.analytic_error_coordinate_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:53:15.284205+00:00
-- url     : https://prove2.me/theorems/66fb8ab1-282d-417d-a131-e701263a04ca
-- title:
--   Analytic error coordinate bounds
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $E\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $R\in \mathbb R$, $δ\in \mathbb R$, $w\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\forall v\in \mathbb C,\quad \bigl(\left(\left(\left\|v\right\|\right)^{2} \le R\right)\Longrightarrow \operatorname{DifferentiableAt}\!\left(\mathbb C, E, v\right)\bigr)\\
--   &\forall v_{1}\in \mathbb C,\quad \bigl(\left(\left(\left\|v_{1}\right\|\right)^{2} \le R\right)\Longrightarrow \left(\left\|\operatorname{deriv}\!\left(E, v_{1}\right)\right\| \le δ\right)\bigr)\\
--   &\forall x\in \mathbb R,\quad \bigl(\left(\left(x\right)^{2} \le R\right)\Longrightarrow \left(\left(\operatorname{Im}\left(E\!\left(x\right)\right) = 0\right) \land \left(\operatorname{Re}\left(E\!\left(\left(\operatorname{I} \, x\right)\right)\right) = 0\right)\right)\bigr)\\
--   &\left(\left(\left\|w\right\|\right)^{2} \le R\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(\left|\operatorname{Re}\left(E\!\left(w\right)\right)\right| \le \left(δ \, \left|\operatorname{Re}\left(w\right)\right|\right)\right) \land \left(\left|\operatorname{Im}\left(E\!\left(w\right)\right)\right| \le \left(δ \, \left|\operatorname{Im}\left(w\right)\right|\right)\right)\right)
--   $$
--
--   This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/higher_powers/Source/AnalyticErrorCoordinates.lean#L6-L38

import Mathlib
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

theorem DerivativeChainPrivate.analytic_error_coordinate_bounds (E : ℂ → ℂ) (R δ : ℝ)
    (hdiff : ∀ v : ℂ, ‖v‖^2 ≤ R → DifferentiableAt ℂ E v)
    (hderiv : ∀ v : ℂ, ‖v‖^2 ≤ R → ‖deriv E v‖ ≤ δ)
    (haxes : ∀ x : ℝ, x^2 ≤ R → (E (x:ℂ)).im=0 ∧ (E (Complex.I*(x:ℂ))).re=0)
    (w : ℂ) (hw : ‖w‖^2 ≤ R) :
    |(E w).re| ≤ (δ)*|w.re| ∧
      |(E w).im| ≤ (δ)*|w.im| := by sorry
