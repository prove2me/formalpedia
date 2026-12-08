-- Prove2me | Theorems.hex_b0.hex_06.Thm_ExpProductFormula_eq_52_61
-- name    : ExpProductFormula.eq_52_61
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:21.492925+00:00
-- url     : https://prove2.me/theorems/b006b41b-32aa-5b7f-88ab-e0009ff45318
-- title:
--   Eqs. (52)–(53) and (60)–(61): G₁ is a first-order and G₂ a second-order approximant of the time-ordered exponential (corrected: A, B smooth)
-- statement:
--   Let $\mathbb A$ be a complete normed complex algebra and $A,B:\mathbb R\to\mathbb A$ smooth, $H=A+B$. The propagator $U$ of $H$ exists, and for every such $U$ and every $t$, as $\Delta t\to0$: $G_1(t+\Delta t;t)=e^{-i\Delta tA(t+\Delta t)}e^{-i\Delta tB(t+\Delta t)}=U(t+\Delta t,t)+O(\Delta t^2)$ and $G_2(t+\Delta t;t)=e^{-(i/2)\Delta tA(t+\Delta t/2)}e^{-i\Delta tB(t+\Delta t/2)}e^{-(i/2)\Delta tA(t+\Delta t/2)}=U(t+\Delta t,t)+O(\Delta t^3)$.
--
--   Differences from the source:
--   - reading: approximant of the first / second order of Δt → local error O(Δt²) / O(Δt³) against the propagator; reason: Eq. (3) convention: an mth-order approximant has error O(x^{m+1})
--   - correction: A(t), B(t) time dependent, regularity not stated → A, B smooth (ContDiff ℝ ∞); reason: some regularity is necessary: with 𝔸 = ℂ, A(s) = √|s|, B = 0 (continuous, so the propagator U(Δt, 0) = e^{−i(2/3)Δt^{3/2}} exists), at t = 0 one has G₁ − U ≈ −(i/3)Δt^{3/2} and G₂ − U ≈ −i(√½ − 2/3)Δt^{3/2}, neither O(Δt²); excluded: time dependence that is not C^∞ (smoothness is the reading of Sect. 4, where 𝒯 = i∂/∂t acts on analytic F; the minimal C^m class is not determined by the source)
--   - encoding: T exp(−i∫_t^{t+Δt}H(s)ds) → any propagator U of H (and existence of one); reason: defining ODE of the time-ordered exponential, as in Eqs. (57)–(58)
--   - reading: (60)–(61), the shift-time forms e^{−iΔtA(t)}e^{−iΔtB(t)}e^{−iΔt𝒯} and e^{−(i/2)Δt𝒯}⋯e^{−(i/2)Δt𝒯} → not stated separately; the explicit products they evaluate to by the shift rule (54) are G₁, G₂; reason: 𝒯 is not an element of the algebra, (54) defines the 𝒯-forms as these products, and the order claims fix the time arguments
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (52)–(53) and (60)–(61), p. 9

import Mathlib
import Definitions.hex_a5.hex_2d.Def_ExpProductFormula_TimeOrdered

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology
open scoped ContDiff

namespace ExpProductFormula

/-- Eqs. (52)–(53) and (60)–(61) (arXiv:math-ph/0506007v1, pp. 9–10). Let `𝔸` be a complete
normed complex algebra and `A, B : ℝ → 𝔸` smooth, `H(t) = A(t) + B(t)`. The time-ordered
exponential `U(t₂, t₁) = T exp(−i∫_{t₁}^{t₂} H(s) ds)` exists, and for every such propagator `U`
and every `t`, as `Δt → 0`:
`G₁(t+Δt; t) = e^{−iΔtA(t+Δt)} e^{−iΔtB(t+Δt)} = U(t+Δt, t) + O(Δt²)` (first order), and
`G₂(t+Δt; t) = e^{−(i/2)ΔtA(t+Δt/2)} e^{−iΔtB(t+Δt/2)} e^{−(i/2)ΔtA(t+Δt/2)}
 = U(t+Δt, t) + O(Δt³)` (second order). -/
theorem eq_52_61 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (A B : ℝ → 𝔸) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    (∃ U : ℝ → ℝ → 𝔸, IsPropagator (A + B) U) ∧
      ∀ U : ℝ → ℝ → 𝔸, IsPropagator (A + B) U → ∀ t : ℝ,
        ((fun Δt : ℝ => G1 A B t Δt - U (t + Δt) t) =O[𝓝 0] fun Δt => Δt ^ 2) ∧
          ((fun Δt : ℝ => G2 A B t Δt - U (t + Δt) t) =O[𝓝 0] fun Δt => Δt ^ 3) := by sorry

end ExpProductFormula
