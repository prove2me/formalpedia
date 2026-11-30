-- Prove2me | Theorems.hex_8e.hex_73.Thm_boundary_pole_asymptotic
-- name    : boundary_pole_asymptotic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:48.339082+00:00
-- url     : https://prove2.me/theorems/8e735668-da4c-571f-88bd-7dcb5e890da4
-- title:
--   boundary pole asymptotic: boundary pole asymptotic
-- statement:
--   **Pole asymptotics.** Functions `φ_i` that are `C¹` near `∂Ω_{r_*}`, vanish on it and have
--   linearly independent normal derivatives have positive definite boundary matrix at every radius
--   `r < r_*` close enough to `r_*`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2232-L2441
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2232-L2441

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem boundary_pole_asymptotic (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U)
    {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {m : ℕ} (V : Set ℂ) (φ : Fin m → ℂ → ℂ)
    (hV : IsOpen V) (hsub : F '' sphere 0 rs ⊆ V) (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) V)
    (hzero : ∀ i, ∀ z ∈ F '' sphere 0 rs, φ i z = 0)
    (hind : ∀ c : Fin m → ℂ, c ≠ 0 → ∃ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ (fun z => ∑ i, c i * φ i z) (F (rs * exp (θ * I))) (-I * dAng F rs θ) ≠ 0)
    (C : ℝ) :
    ∀ᶠ r in 𝓝[<] rs, ∀ c : Fin m → ℂ, c ≠ 0 →
      0 < qform (bdMat (fun i => trc F (φ i) r) (fun i => bdDer F (φ i) r) C) c := by sorry
