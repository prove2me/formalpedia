-- Prove2me | Theorems.hex_83.hex_d2.Thm_ExpProductFormula_eq_57_58
-- name    : ExpProductFormula.eq_57_58
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:21.18936+00:00
-- url     : https://prove2.me/theorems/83d2ecc0-8442-5853-8bb9-31b83333662f
-- title:
--   Eqs. (57)–(58): the time-ordered exponential is the limit of the ordered products e^{−i(Δt/n)H(t+Δt)}⋯e^{−i(Δt/n)H(t+Δt/n)}
-- statement:
--   Let $\mathbb A$ be a complete normed complex algebra and $H:\mathbb R\to\mathbb A$ continuous. The time-ordered exponential $T\exp(-i\int_t^{t+\Delta t}H(s)ds)$, i.e. the propagator $U(t+\Delta t,t)$ of $i\partial U=HU$, $U(t,t)=I$, exists, and for every such propagator and all $t,\Delta t$, the ordered products $e^{-i(\Delta t/n)H(t+\Delta t)}e^{-i(\Delta t/n)H(t+(n-1)\Delta t/n)}\cdots e^{-i(\Delta t/n)H(t+\Delta t/n)}$ converge to $U(t+\Delta t,t)$ as $n\to\infty$ (Eq. (58), which is how the paper evaluates $e^{-i\Delta t(H(t)+\mathcal T)}$ in (57)).
--
--   Differences from the source:
--   - reading: T[exp(−i∫H)] = e^{−iΔt(H(t)+𝒯)} with the shift-time operator 𝒯 acting to its left → the propagator is the limit of the ordered products (58); reason: 𝒯 is not an element of the algebra; the paper proves (57) through (58), which is what is stated
--   - reading: time-dependent Hamiltonian H(t), regularity not stated → H continuous with values in a complete normed complex algebra; reason: continuity makes the propagator exist and the Riemann products converge; excluded: discontinuous H
--   - encoding: T exp(−i∫_t^{t+Δt}H(s)ds) → any U with U(t₁,t₁) = 1 and ∂_{t₂}U(t₂,t₁) = −iH(t₂)U(t₂,t₁) (and existence of one); reason: the defining Schrödinger equation of the time-ordered exponential; the propagator is unique
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (57)–(58), p. 9

import Mathlib
import Definitions.hex_a5.hex_2d.Def_ExpProductFormula_TimeOrdered

set_option autoImplicit false

open NormedSpace Filter Topology

namespace ExpProductFormula

/-- Eqs. (57)–(58) (arXiv:math-ph/0506007v1, p. 9). Let `𝔸` be a complete normed complex algebra
and `H : ℝ → 𝔸` continuous. The time-ordered exponential
`T exp(−i∫_t^{t+Δt} H(s) ds)` (the propagator `U(t+Δt, t)` of `i∂U = H U`, `U(t,t) = I`) exists,
and for every propagator `U`, every `t` and every `Δt`, it is the limit of the ordered products
`e^{−i(Δt/n)H(t+Δt)} e^{−i(Δt/n)H(t+(n−1)Δt/n)} ⋯ e^{−i(Δt/n)H(t+Δt/n)}` as `n → ∞`
(the right-hand side of (57), `e^{−iΔt(H(t)+T)}`, evaluated through its Trotter limit (58)). -/
theorem eq_57_58 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H : ℝ → 𝔸) (hH : Continuous H) :
    (∃ U : ℝ → ℝ → 𝔸, IsPropagator H U) ∧
      ∀ U : ℝ → ℝ → 𝔸, IsPropagator H U → ∀ t Δt : ℝ,
        Tendsto (fun n : ℕ => orderedProduct H t Δt n) atTop (𝓝 (U (t + Δt) t)) := by sorry

end ExpProductFormula
