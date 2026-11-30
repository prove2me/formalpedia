-- Prove2me | Theorems.hex_7e.hex_5e.Thm_exists_resonance_radius
-- name    : exists_resonance_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:42:55.567739+00:00
-- url     : https://prove2.me/theorems/7e5e3da4-f694-5ad1-ac68-6e90c20ff812
-- title:
--   exists resonance radius: exists resonance radius
-- statement:
--   If `λ_j(F(𝔻)) ≤ k²`, then
--   `λ_j(F(r𝔻)) = k²` for some `r ∈ (0, 1]`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3052-L3069
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3052-L3069

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_resonance_radius (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hlam : dirichletEigenvalue (F '' ball 0 1) j ≤ ENNReal.ofReal (k ^ 2)) :
    ∃ r ∈ Ioc (0 : ℝ) 1, dirichletEigenvalue (F '' ball 0 r) j = ENNReal.ofReal (k ^ 2) := by sorry
