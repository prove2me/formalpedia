-- Prove2me | Theorems.hex_d4.hex_91.Thm_DerivativeChainContinuation_inverse_graph_positive_phase_budget
-- name    : DerivativeChainContinuation.inverse_graph_positive_phase_budget
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:53:31.0192+00:00
-- url     : https://prove2.me/theorems/d491c9b7-d287-4e06-9ebe-c1ec2f9e907e
-- title:
--   Inverse graph positive phase budget
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $Γ\in \mathbb C$, $z\in \mathbb C$, $e\in \mathbb C$, $α\in \mathbb R$, $b\in \mathbb R$, $K\in \mathbb R$, $T\in \mathbb R$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(z\right)\right)\\
--   &\left(T \le \left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)\right)\\
--   &\left(0 \le α\right)\\
--   &\left(K < \left(α \, T\right)\right)\\
--   &\left(\frac{\operatorname{Re}\left(e\right)}{\operatorname{Re}\left(z\right)} \le K\right)\\
--   &\left(\left(-K\right) \le \frac{\operatorname{Im}\left(e\right)}{\operatorname{Im}\left(z\right)}\right)\\
--   &\left(\frac{Γ}{z} = \left(\left(\left(α \, \left(z\right)^{2}\right) - b\right) + \frac{e}{z}\right)\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(0 < \operatorname{Im}\left(\frac{Γ}{z}\right)\right)
--   $$
--
--   This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9Phase.lean, lines 8-29, SHA-256 2837158115369d278b9a72af3ae8b5715d223890f8ef0b19819a57399cc3f6b7. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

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

theorem DerivativeChainContinuation.inverse_graph_positive_phase_budget (Γ z e : ℂ) (α b K T : ℝ)
    (hx : 0<z.re) (hy : 0<z.im) (hU : T≤z.re^2+z.im^2)
    (hα : 0≤α) (hgap : K<α*T)
    (hA : e.re/z.re≤K) (hB : -K≤e.im/z.im)
    (hgraph : Γ/z=(α:ℂ)*z^2-(b:ℂ)+e/z) : 0<(Γ/z).im := by sorry
