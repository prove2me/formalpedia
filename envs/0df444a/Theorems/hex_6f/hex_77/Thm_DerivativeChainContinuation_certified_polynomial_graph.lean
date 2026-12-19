-- Prove2me | Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
-- name    : DerivativeChainContinuation.certified_polynomial_graph
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:54:42.567199+00:00
-- url     : https://prove2.me/theorems/6f77e12c-c1a9-4eae-bd32-75a5ae4ea840
-- title:
--   Certified polynomial graph
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $n\in \mathbb N$, $c\colon \bigl(I_{\left(n + 2\right)}\longrightarrow \mathbb R\bigr)$, $W\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $M\in \mathbb R$. Assume
--
--   $$
--   \begin{aligned}
--   &\operatorname{DifferentiableOn}\!\left(\mathbb C, W, B(0,2)\right)\\
--   &\forall t\in \mathbb C,\quad \bigl(\left(\left\|t\right\| < 2\right)\Longrightarrow \left(\left\|\left(W\!\left(t\right) - \operatorname{realPowerPolynomial}\!\left(c, t\right)\right)\right\| \le M\right)\bigr)\\
--   &\forall x\in \mathbb R,\quad \bigl(\left(\left|x\right| < 2\right)\Longrightarrow \left(\operatorname{Im}\left(W\!\left(x\right)\right) = 0\right)\bigr)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\forall t_{1}\in \mathbb C,\quad \left(W\!\left(t_{1}\right) = \left(\left(\operatorname{certifiedGraphAlpha}\!\left(W\right) - \left(\operatorname{certifiedGraphSlope}\!\left(W\right) \, t_{1}\right)\right) + \left(\left(t_{1}\right)^{2} \, \left(\operatorname{realPowerPolynomial}\!\left(\bigl(i\in I_{n}\longmapsto c\!\left(\left(\left(i+1\right)+1\right)\right)\bigr), t_{1}\right) + \operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right), t_{1}\right)\right)\right)\right)\right) \land \left(\left(\left|\left(\operatorname{certifiedGraphAlpha}\!\left(W\right) - c\!\left(0\right)\right)\right| \le M\right) \land \left(\left(\left|\left(\operatorname{certifiedGraphSlope}\!\left(W\right) + c\!\left(\left(0+1\right)\right)\right)\right| \le M\right) \land \left(\operatorname{DifferentiableOn}\!\left(\mathbb C, \operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right)\right), B(0,2)\right) \land \left(\forall t_{2}\in \mathbb C,\quad \bigl(\left(\left\|t_{2}\right\| < 2\right)\Longrightarrow \left(\left\|\operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right), t_{2}\right)\right\| \le M\right)\bigr) \land \forall x_{1}\in \mathbb R,\quad \bigl(\left(\left|x_{1}\right| < 2\right)\Longrightarrow \left(\operatorname{Im}\left(\operatorname{certifiedGraphTail}\!\left(W, \operatorname{realPowerPolynomial}\!\left(c\right), x_{1}\right)\right) = 0\right)\bigr)\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.certifiedGraphAlpha`, `DerivativeChainContinuation.certifiedGraphSlope`, `DerivativeChainContinuation.certifiedGraphTail`, `DerivativeChainContinuation.realPowerPolynomial` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedPolynomialGraph.lean, lines 33-54, SHA-256 43c4ad64a617ea35873bb15551680cf329a2d9229ef6e09b924e67544adda9f9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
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

theorem DerivativeChainContinuation.certified_polynomial_graph (n : ℕ) (c : Fin (n+2) → ℝ) (W : ℂ → ℂ) (M : ℝ)
    (hW : DifferentiableOn ℂ W (Metric.ball 0 2))
    (hnear : ∀ t : ℂ,‖t‖<2 → ‖W t-realPowerPolynomial c t‖≤M)
    (hreal : ∀ x : ℝ,|x|<2 → (W (x:ℂ)).im=0) :
    (∀ t,W t=(certifiedGraphAlpha W:ℂ)-(certifiedGraphSlope W:ℂ)*t+
      t^2*(realPowerPolynomial (fun i : Fin n => c i.succ.succ) t+
        certifiedGraphTail W (realPowerPolynomial c) t)) ∧
    |certifiedGraphAlpha W-c 0|≤M ∧ |certifiedGraphSlope W+c (0:Fin (n+1)).succ|≤M ∧
    DifferentiableOn ℂ (certifiedGraphTail W (realPowerPolynomial c)) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail W (realPowerPolynomial c) t‖≤M) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail W (realPowerPolynomial c) (x:ℂ)).im=0) := by sorry
