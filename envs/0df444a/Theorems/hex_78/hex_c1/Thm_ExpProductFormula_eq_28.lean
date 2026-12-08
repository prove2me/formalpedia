-- Prove2me | Theorems.hex_78.hex_c1.Thm_ExpProductFormula_eq_28
-- name    : ExpProductFormula.eq_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:41.363209+00:00
-- url     : https://prove2.me/theorems/78c14056-5716-5ade-8765-0a6f5996a0a9
-- title:
--   Eq. (28): the spin of H = σᶻ + Γσˣ precesses about (Γ, 0, 1) with period T = π/√(1 + Γ²)
-- statement:
--   For real $\Gamma$, $H=\sigma^z+\Gamma\sigma^x$ (26), $\psi(t)=e^{-itH}\psi(0)$ with $\psi(0)=(1,0)^T$ (27) and $T=\pi/\sqrt{1+\Gamma^2}$: (a) $e^{-iTH}=-I$, so the state returns (up to phase) after $T$; (b) if $\Gamma\ne0$, $T$ is the least such time: for $0<t<T$, $\psi(t)$ is not a multiple of $\psi(0)$; (c) $\psi(t)$ stays normalized and its spin component along the field $(\Gamma,0,1)$, $\langle\psi(t)|\Gamma\sigma^x+\sigma^z|\psi(t)\rangle$, keeps the value $1$ (precession about the field axis).
--
--   Differences from the source:
--   - reading: period T of the precession → e^{−iTH} = −I (return of the state) and minimality of T among return times for Γ ≠ 0; reason: "period" is the least t > 0 with ψ(t) ∝ ψ(0); for Γ = 0 the up spin is stationary, so minimality excludes Γ = 0; the return clause holds for all Γ
--   - reading: precession around the axis of the magnetic field (Γ, 0, 1) → conservation of the norm and of the spin component along (Γ, 0, 1); reason: a rotation about the field axis keeps the component along the axis; together with (a)–(b) this is the precession
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (28), p. 4

import Mathlib
import Definitions.hex_4b.hex_80.Def_ExpProductFormula_Spin

set_option autoImplicit false

open NormedSpace Matrix

namespace ExpProductFormula

/-- Eq. (28) (arXiv:math-ph/0506007v1, p. 4). For real `Γ`, let `H = σᶻ + Γσˣ` (Eq. (26)),
`ψ(t) = e^{−itH} ψ(0)` with the up-spin state `ψ(0) = (1, 0)ᵀ` (Eq. (27)), and
`T = π/√(1 + Γ²)`.
(a) `e^{−iTH} = −I`, so `ψ(T) = −ψ(0)`: after time `T` the spin is back in its initial state;
(b) if `Γ ≠ 0`, `T` is the least such time: for `0 < t < T`, `ψ(t)` is not a multiple of `ψ(0)`;
(c) the motion is a precession about the field axis `(Γ, 0, 1)`: `ψ(t)` stays normalized and
the component of the spin along the axis, `⟨ψ(t)|H|ψ(t)⟩ = ⟨ψ(t)|(Γσˣ + σᶻ)|ψ(t)⟩`, keeps its
initial value `1` for every `t`. -/
theorem eq_28 (Γ : ℝ) :
    exp ((-(Complex.I * ((Real.pi / Real.sqrt (1 + Γ ^ 2) : ℝ) : ℂ))) • spinH Γ) = -1 ∧
    (Γ ≠ 0 → ∀ t : ℝ, 0 < t → t < Real.pi / Real.sqrt (1 + Γ ^ 2) →
      ¬ ∃ c : ℂ, exp ((-(Complex.I * (t : ℂ))) • spinH Γ) *ᵥ upState = c • upState) ∧
    (∀ t : ℝ,
      star (exp ((-(Complex.I * (t : ℂ))) • spinH Γ) *ᵥ upState) ⬝ᵥ
          (exp ((-(Complex.I * (t : ℂ))) • spinH Γ) *ᵥ upState) = 1 ∧
        star (exp ((-(Complex.I * (t : ℂ))) • spinH Γ) *ᵥ upState) ⬝ᵥ
          (spinH Γ *ᵥ (exp ((-(Complex.I * (t : ℂ))) • spinH Γ) *ᵥ upState)) = 1) := by sorry

end ExpProductFormula
