-- Prove2me | Theorems.hex_6d.hex_14.Thm_herglotz_holonomy_bound
-- name    : herglotz_holonomy_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:37.691336+00:00
-- url     : https://prove2.me/theorems/6d1455ad-2695-59ca-a2e2-b382ce29630d
-- title:
--   herglotz holonomy bound: herglotz holonomy bound
-- statement:
--   **Herglotz–holonomy bound.** In the setting of `herglotz_holonomy_estimate`, with
--   `h = u_a ∘ γ`, the conormal derivative `N(θ) = |γ'| ∂_ν u_a(γ θ) = D u_a(γ θ)(-i γ'(θ))` and
--   `∂_θ h = D u_a(γ θ)(γ'(θ))`:
--   `2 Im ⟪v, V v⟫ ≥ -Re ∫₀^{2π} conj h (N - i ∂_θ h) - 2Λ²` and `‖v - V v‖ ≤ Λ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9277-L9312
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9277-L9312

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)

theorem herglotz_holonomy_bound {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {r : ℝ} (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) (a : CircFun) :
    let γ : ℝ → ℂ := fun θ => F (r * exp (θ * I))
    let u := herglotzWave k a
    let v := herglotzVec k a (γ 0)
    let Λ := ∫ θ in (0 : ℝ)..(2 * π), |k| / 2 * ‖dAng F r θ‖ * ‖u (γ θ)‖
    ‖v - holV F k r v‖ ≤ Λ ∧
      -(∫ θ in (0 : ℝ)..(2 * π), conj (u (γ θ)) *
          (fderiv ℝ u (γ θ) (-I * dAng F r θ) - I * fderiv ℝ u (γ θ) (dAng F r θ))).re -
        2 * Λ ^ 2 ≤ 2 * (⟪v, holV F k r v⟫_ℂ).im := by sorry
