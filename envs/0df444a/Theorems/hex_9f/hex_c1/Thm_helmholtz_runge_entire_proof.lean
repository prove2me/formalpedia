-- Prove2me | Theorems.hex_9f.hex_c1.Thm_helmholtz_runge_entire_proof
-- name    : helmholtz_runge_entire_proof
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:53.53433+00:00
-- url     : https://prove2.me/theorems/9fc1bd88-674e-5853-91b4-c6ce20553ce9
-- title:
--   helmholtz runge entire proof: helmholtz runge entire proof
-- statement:
--   **Runge approximation for the Helmholtz equation** on `F(r_* 𝔻)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4865-L4955
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4865-L4955

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform
open MeasureTheory Set Real Metric Complex Filter Topology

theorem helmholtz_runge_entire_proof (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : ℂ → ℂ, IsHelmholtzOn k ψ univ ∧ ∀ z ∈ F '' closedBall 0 r,
      ‖ψ z - φ z‖ < ε ∧ ‖fderiv ℝ ψ z - fderiv ℝ φ z‖ < ε := by sorry
