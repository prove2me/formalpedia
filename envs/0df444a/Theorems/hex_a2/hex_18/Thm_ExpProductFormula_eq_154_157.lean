-- Prove2me | Theorems.hex_a2.hex_18.Thm_ExpProductFormula_eq_154_157
-- name    : ExpProductFormula.eq_154_157
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:18.590175+00:00
-- url     : https://prove2.me/theorems/a218e2e2-824e-5e49-94de-2900c9e25861
-- title:
--   Eqs. (154)–(157): ⟨σ|e^{aσˣ}|σ'⟩ = cosh a or sinh a, written as exp(γσσ' + δ) with γ = −½ log tanh a, δ = ½ log(½ sinh 2a)
-- statement:
--   Let $a$ be real (the paper's $a=\beta\Gamma/n$). (a) In the basis (up, down), $e^{a\sigma^x}=\begin{pmatrix}\cosh a&\sinh a\\\sinh a&\cosh a\end{pmatrix}$ (154). (b) If $a>0$, with $\gamma=-\frac12\log\tanh a$ and $\delta=\frac12\log(\frac12\sinh2a)$ (157), every matrix element is $\langle\sigma|e^{a\sigma^x}|\sigma'\rangle=\exp(\gamma\sigma\sigma'+\delta)$ for $\sigma,\sigma'=\pm1$ (155), and $e^{\gamma+\delta}=\cosh a$, $e^{-\gamma+\delta}=\sinh a$ (156).
--
--   Differences from the source:
--   - reading: a = βΓ/n with β, Γ physical (sign unstated) → (154) for every real a; (155)–(157) for a > 0; reason: the logarithms of (157) need tanh a > 0 and sinh 2a > 0; excluded: a = 0 (γ infinite) and a < 0 (no real δ)
--   - generalization: a = βΓ/n → any a (any a > 0 for (155)–(157)); reason: specializes to a = βΓ/n
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (154)–(157), p. 19

import Mathlib
import Definitions.hex_4b.hex_80.Def_ExpProductFormula_Spin

set_option autoImplicit false

open NormedSpace

namespace ExpProductFormula

/-- Eqs. (154)–(157) (arXiv:math-ph/0506007v1, p. 19). Let `a` be real (the paper's `a = βΓ/n`).
(a) (Eq. (154)) In the `σᶻ` basis (up, down), `e^{aσˣ} = [[cosh a, sinh a], [sinh a, cosh a]]`.
(b) (Eqs. (155)–(157)) If `a > 0`, with `γ = −(1/2) log tanh a` and `δ = (1/2) log((1/2) sinh 2a)`,
every matrix element is `⟨σ|e^{aσˣ}|σ'⟩ = exp(γσσ' + δ)` (`σ, σ' = ±1`), and
`e^{γ+δ} = cosh a`, `e^{−γ+δ} = sinh a`. -/
theorem eq_154_157 :
    (∀ a : ℝ, exp (a • sigmaX) =
      !![((Real.cosh a : ℝ) : ℂ), ((Real.sinh a : ℝ) : ℂ); ((Real.sinh a : ℝ) : ℂ),
        ((Real.cosh a : ℝ) : ℂ)]) ∧
    ∀ a : ℝ, 0 < a →
      (∀ s s' : Fin 2, exp (a • sigmaX) s s' =
        ((Real.exp (gammaT a * spinVal s * spinVal s' + deltaT a) : ℝ) : ℂ)) ∧
      Real.exp (gammaT a + deltaT a) = Real.cosh a ∧
      Real.exp (-gammaT a + deltaT a) = Real.sinh a := by sorry

end ExpProductFormula
