-- Prove2me | Theorems.hex_75.hex_e6.Thm_DerivativeChainContinuation_bounded_odd_error_deriv
-- name    : DerivativeChainContinuation.bounded_odd_error_deriv
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:53:40.226762+00:00
-- url     : https://prove2.me/theorems/75e6888d-828c-4ab9-be28-eda67cf2c592
-- title:
--   Bounded odd error deriv
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $H\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $M\in \mathbb R$, $w\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\operatorname{DifferentiableOn}\!\left(\mathbb C, H, B(0,2)\right)\\
--   &\forall t\in \mathbb C,\quad \bigl(\left(\left\|t\right\| < 2\right)\Longrightarrow \left(\left\|H\!\left(t\right)\right\| \le M\right)\bigr)\\
--   &\left(\left(\left\|w\right\|\right)^{2} \le \frac{5}{3}\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left\|\operatorname{deriv}\!\left(\operatorname{oddHolomorphicError}\!\left(H\right), w\right)\right\| \le \left(28 \, M\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.oddHolomorphicError` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/continuation_formal/Source/BoundedOddError.lean#L24-L46

import Mathlib
import Definitions.hex_fb.hex_6b.Def_DerivativeChainContinuation_BoundedOddError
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

theorem DerivativeChainContinuation.bounded_odd_error_deriv (H : ℂ → ℂ) (M : ℝ)
    (hhol : DifferentiableOn ℂ H (Metric.ball 0 2))
    (hH : ∀ t : ℂ,‖t‖ < 2 → ‖H t‖ ≤ M) (w : ℂ) (hw : ‖w‖^2 ≤ 5/3) :
    ‖deriv (oddHolomorphicError H) w‖ ≤ 28*M := by sorry
