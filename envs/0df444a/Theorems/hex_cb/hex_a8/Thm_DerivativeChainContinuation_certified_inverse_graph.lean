-- Prove2me | Theorems.hex_cb.hex_a8.Thm_DerivativeChainContinuation_certified_inverse_graph
-- name    : DerivativeChainContinuation.certified_inverse_graph
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:53:30.247108+00:00
-- url     : https://prove2.me/theorems/cba8e643-bd80-45cc-a3f4-45b56ef38a89
-- title:
--   Certified inverse graph
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $W\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $P\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $Q\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $a\in \mathbb R$, $b\in \mathbb R$, $M\in \mathbb R$. Assume
--
--   $$
--   \begin{aligned}
--   &\operatorname{DifferentiableOn}\!\left(\mathbb C, W, B(0,2)\right)\\
--   &\operatorname{Differentiable}\!\left(\mathbb C, P\right)\\
--   &\operatorname{DifferentiableAt}\!\left(\mathbb C, Q, 0\right)\\
--   &\forall t\in \mathbb C,\quad \left(P\!\left(t\right) = \left(\left(a + \left(b \, t\right)\right) + \left(\left(t\right)^{2} \, Q\!\left(t\right)\right)\right)\right)\\
--   &\forall t_{1}\in \mathbb C,\quad \bigl(\left(\left\|t_{1}\right\| < 2\right)\Longrightarrow \left(\left\|\left(W\!\left(t_{1}\right) - P\!\left(t_{1}\right)\right)\right\| \le M\right)\bigr)\\
--   &\forall x\in \mathbb R,\quad \bigl(\left(\left|x\right| < 2\right)\Longrightarrow \left(\operatorname{Im}\left(W\!\left(x\right)\right) = 0\right)\bigr)\\
--   &\forall x_{1}\in \mathbb R,\quad \left(\operatorname{Im}\left(P\!\left(x_{1}\right)\right) = 0\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\forall t_{2}\in \mathbb C,\quad \left(W\!\left(t_{2}\right) = \left(\left(\operatorname{certifiedGraphAlpha}\!\left(W\right) - \left(\operatorname{certifiedGraphSlope}\!\left(W\right) \, t_{2}\right)\right) + \left(\left(t_{2}\right)^{2} \, \left(Q\!\left(t_{2}\right) + \operatorname{certifiedGraphTail}\!\left(W, P, t_{2}\right)\right)\right)\right)\right) \land \left(\left(\left|\left(\operatorname{certifiedGraphAlpha}\!\left(W\right) - a\right)\right| \le M\right) \land \left(\left(\left|\left(\operatorname{certifiedGraphSlope}\!\left(W\right) + b\right)\right| \le M\right) \land \left(\operatorname{DifferentiableOn}\!\left(\mathbb C, \operatorname{certifiedGraphTail}\!\left(W, P\right), B(0,2)\right) \land \left(\forall t_{3}\in \mathbb C,\quad \bigl(\left(\left\|t_{3}\right\| < 2\right)\Longrightarrow \left(\left\|\operatorname{certifiedGraphTail}\!\left(W, P, t_{3}\right)\right\| \le M\right)\bigr) \land \forall x_{2}\in \mathbb R,\quad \bigl(\left(\left|x_{2}\right| < 2\right)\Longrightarrow \left(\operatorname{Im}\left(\operatorname{certifiedGraphTail}\!\left(W, P, x_{2}\right)\right) = 0\right)\bigr)\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.certifiedGraphAlpha`, `DerivativeChainContinuation.certifiedGraphSlope`, `DerivativeChainContinuation.certifiedGraphTail` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedInverseGraph.lean, lines 13-88, SHA-256 0efea49e3dab1a03fcf2cad9c496c4552c250065b5e8ed6ca411146e0d2e48d9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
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

theorem DerivativeChainContinuation.certified_inverse_graph (W P Q : ℂ → ℂ) (a b M : ℝ)
    (hW : DifferentiableOn ℂ W (Metric.ball 0 2))
    (hP : Differentiable ℂ P) (hQ : DifferentiableAt ℂ Q 0)
    (hidentity : ∀ t,P t=(a:ℂ)+(b:ℂ)*t+t^2*Q t)
    (hnear : ∀ t : ℂ,‖t‖ < 2 → ‖W t-P t‖ ≤ M)
    (hrealW : ∀ x : ℝ,|x| < 2 → (W (x:ℂ)).im=0)
    (hrealP : ∀ x : ℝ,(P (x:ℂ)).im=0) :
    (∀ t,W t=(certifiedGraphAlpha W:ℂ)-(certifiedGraphSlope W:ℂ)*t+
      t^2*(Q t+certifiedGraphTail W P t)) ∧
    |certifiedGraphAlpha W-a| ≤ M ∧ |certifiedGraphSlope W+b| ≤ M ∧
    DifferentiableOn ℂ (certifiedGraphTail W P) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖ < 2 → ‖certifiedGraphTail W P t‖ ≤ M) ∧
    (∀ x : ℝ,|x| < 2 → (certifiedGraphTail W P (x:ℂ)).im=0) := by sorry
