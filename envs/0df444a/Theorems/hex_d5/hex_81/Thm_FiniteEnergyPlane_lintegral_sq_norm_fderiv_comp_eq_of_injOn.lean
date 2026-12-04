-- Prove2me | Theorems.hex_d5.hex_81.Thm_FiniteEnergyPlane_lintegral_sq_norm_fderiv_comp_eq_of_injOn
-- name    : FiniteEnergyPlane.lintegral_sq_norm_fderiv_comp_eq_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T00:39:54.160604+00:00
-- url     : https://prove2.me/theorems/d5818269-4b44-5b0c-aca9-bab2f8644136
-- title:
--   Conformal invariance of the Dirichlet integral under injective holomorphic maps
-- statement:
--   Let $E$ be a real normed space, $W\subset\mathbb{C}$ measurable, $f:\mathbb{C}\to\mathbb{C}$ complex differentiable at every point of $W$ and injective on $W$, and $v:\mathbb{C}\to E$ real differentiable at $f(z)$ for every $z\in W$. Then
--   $$\int_W |D(v\circ f)|^2 \;=\; \int_{f(W)} |Dv|^2 .$$
--
--   Role: transports finiteness of the Dirichlet energy along conformal reparametrizations of the domain, e.g. Möbius maps between disks and half-planes.
--
--   **Formalization Note** $|D\cdot|$ is the operator norm of the real derivative `fderiv ℝ`, and both sides are lower Lebesgue integrals of `ENNReal.ofReal (‖·‖ ^ 2)` for Lebesgue measure on $\mathbb{C}$.
-- source:
--   Standard (inverse function theorem / change of variables)

import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal

/-- Conformal invariance of the Dirichlet integral. Let `W ⊆ ℂ` be measurable, `f : ℂ → ℂ` complex
differentiable at every point of `W` and injective on `W`, and `v : ℂ → E` real differentiable at
`f z` for every `z ∈ W`, with `E` a real normed space. Then
`∫_W ‖D(v ∘ f)‖² = ∫_{f(W)} ‖Dv‖²`, where `‖·‖` is the operator norm of the real derivative. -/
theorem lintegral_sq_norm_fderiv_comp_eq_of_injOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ℂ → E) (f : ℂ → ℂ) (W : Set ℂ) (hW : MeasurableSet W)
    (hf : ∀ z ∈ W, DifferentiableAt ℂ f z) (hinj : Set.InjOn f W)
    (hv : ∀ z ∈ W, DifferentiableAt ℝ v (f z)) :
    ∫⁻ z in W, ENNReal.ofReal (‖fderiv ℝ (fun z => v (f z)) z‖ ^ 2) =
      ∫⁻ z in f '' W, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
