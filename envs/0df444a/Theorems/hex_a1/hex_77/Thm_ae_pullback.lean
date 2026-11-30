-- Prove2me | Theorems.hex_a1.hex_77.Thm_ae_pullback
-- name    : ae_pullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:28:56.260846+00:00
-- url     : https://prove2.me/theorems/a1777596-f74d-5bdc-bea3-f41a899906d0
-- title:
--   ae pullback: ae pullback
-- statement:
--   Null sets of `G(𝔻)` pull back to null sets of `𝔻`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1294-L1314
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1294-L1314

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem ae_pullback {g : ℂ → ℂ} (hΩ : IsOpen (G '' ball 0 1))
    (hgd : DifferentiableOn ℂ g (G '' ball 0 1)) (hgG : ∀ z ∈ ball (0 : ℂ) 1, g (G z) = z)
    {F : ℂ → ℝ} (hF : F =ᵐ[volume.restrict (G '' ball 0 1)] 0) :
    ∀ᵐ η ∂(volume.restrict (ball (0 : ℂ) 1)), F (G η) = 0 := by sorry
