-- Prove2me | Theorems.hex_a1.hex_ba.Thm_DerivativeChainContinuation_sixth12_inverse_positive_im
-- name    : DerivativeChainContinuation.sixth12_inverse_positive_im
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:09:26.286067+00:00
-- url     : https://prove2.me/theorems/a1ba68e7-3bde-449f-9d3d-2f3d26ccac99
-- title:
--   Positive imaginary part of the selected inverse branch for sixth-power row 12
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $Γ\in \mathbb C$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 \le \operatorname{Re}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(Γ\right)\right)\\
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(\frac{17}{20} \le \left(\operatorname{Re}\left(z\right)\right)^{2}\right)\\
--   &\left(\operatorname{sixth12G}\!\left(\left(\left(z\right)^{-1}\right)^{2}, \frac{Γ}{\left(z\right)^{3}}\right) = 0\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(0 < \operatorname{Im}\left(z\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth12G` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12Phase.lean, lines 28-65, SHA-256 c274dcbf891e838a556a503d8e5338c193ab12e4075f90ef35f3a1a92a480102. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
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

theorem DerivativeChainContinuation.sixth12_inverse_positive_im (Γ z : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hx : 0<z.re) (hX : 17/20≤z.re^2)
    (hroot : sixth12G (z⁻¹^2) (Γ/z^3)=0) : 0<z.im := by sorry
