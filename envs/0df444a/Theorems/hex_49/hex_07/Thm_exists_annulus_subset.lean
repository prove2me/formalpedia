-- Prove2me | Theorems.hex_49.hex_07.Thm_exists_annulus_subset
-- name    : exists_annulus_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:34.89715+00:00
-- url     : https://prove2.me/theorems/4907c131-e73a-5fb6-a86d-4c9a2117e8fc
-- title:
--   exists annulus subset: exists annulus subset
-- statement:
--   A closed annulus `a ≤ |z| ≤ r_*` is mapped by `F` into an open set `V ⊇ F(r_* 𝕋)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2198-L2215
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2198-L2215

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem exists_annulus_subset (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) {rs : ℝ}
    (hrs : rs ∈ Ioc (0 : ℝ) 1) {V : Set ℂ} (hV : IsOpen V) (hsub : F '' sphere 0 rs ⊆ V) :
    ∃ a ∈ Ioo 0 rs, ∀ ρ ∈ Icc a rs, ∀ θ : ℝ, F (ρ * exp (θ * I)) ∈ V := by sorry
