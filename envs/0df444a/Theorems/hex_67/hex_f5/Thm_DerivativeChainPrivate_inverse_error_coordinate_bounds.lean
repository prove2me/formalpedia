-- Prove2me | Theorems.hex_67.hex_f5.Thm_DerivativeChainPrivate_inverse_error_coordinate_bounds
-- name    : DerivativeChainPrivate.inverse_error_coordinate_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:53:27.649608+00:00
-- url     : https://prove2.me/theorems/67f53c2d-9250-4695-b32a-431fb7eafef6
-- title:
--   Inverse error coordinate bounds
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $E\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $γ\in \mathbb R$, $δ\in \mathbb R$, $z\in \mathbb C$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 < \operatorname{Re}\left(z\right)\right)\\
--   &\left(0 < \operatorname{Im}\left(z\right)\right)\\
--   &\left(\left(\left|\operatorname{Re}\left(E\!\left(\left(z\right)^{-1}\right)\right)\right| \le \left(δ \, \left|\operatorname{Re}\left(\left(z\right)^{-1}\right)\right|\right)\right) \land \left(\left|\operatorname{Im}\left(E\!\left(\left(z\right)^{-1}\right)\right)\right| \le \left(δ \, \left|\operatorname{Im}\left(\left(z\right)^{-1}\right)\right|\right)\right)\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(\frac{\left(γ - δ\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)} \le \frac{\operatorname{Re}\left(\left(\left(γ \, \left(z\right)^{-1}\right) + E\!\left(\left(z\right)^{-1}\right)\right)\right)}{\operatorname{Re}\left(z\right)}\right) \land \left(\left(\frac{\operatorname{Re}\left(\left(\left(γ \, \left(z\right)^{-1}\right) + E\!\left(\left(z\right)^{-1}\right)\right)\right)}{\operatorname{Re}\left(z\right)} \le \frac{\left(γ + δ\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)}\right) \land \left(\left(\frac{\left(-\left(γ + δ\right)\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)} \le \frac{\operatorname{Im}\left(\left(\left(γ \, \left(z\right)^{-1}\right) + E\!\left(\left(z\right)^{-1}\right)\right)\right)}{\operatorname{Im}\left(z\right)}\right) \land \left(\frac{\operatorname{Im}\left(\left(\left(γ \, \left(z\right)^{-1}\right) + E\!\left(\left(z\right)^{-1}\right)\right)\right)}{\operatorname{Im}\left(z\right)} \le \frac{\left(-\left(γ - δ\right)\right)}{\left(\left(\operatorname{Re}\left(z\right)\right)^{2} + \left(\operatorname{Im}\left(z\right)\right)^{2}\right)}\right)\right)\right)\right)
--   $$
--
--   This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/higher_powers/Source/InverseErrorCoordinates.lean#L5-L46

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

theorem DerivativeChainPrivate.inverse_error_coordinate_bounds (E : ℂ → ℂ) (γ δ : ℝ) (z : ℂ)
    (hx : 0 < z.re) (hy : 0 < z.im)
    (herr : |(E z⁻¹).re| ≤ δ*|(z⁻¹).re| ∧ |(E z⁻¹).im| ≤ δ*|(z⁻¹).im|) :
    let e := (γ:ℂ)*z⁻¹+E z⁻¹
    let U := z.re^2+z.im^2
    (γ-δ)/U ≤ e.re/z.re ∧ e.re/z.re ≤ (γ+δ)/U ∧
      -(γ+δ)/U ≤ e.im/z.im ∧ e.im/z.im ≤ -(γ-δ)/U := by sorry
