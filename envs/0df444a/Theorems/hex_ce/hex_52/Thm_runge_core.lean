-- Prove2me | Theorems.hex_ce.hex_52.Thm_runge_core
-- name    : runge_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:39.36516+00:00
-- url     : https://prove2.me/theorems/ce5244c0-dbe2-5930-b77b-bb6fdad7e7cb
-- title:
--   runge core: runge core
-- statement:
--   The core duality statement.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4191-L4217
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4191-L4217

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem runge_core {k : ℝ} (hk : 0 < k) {Ω A : Set ℂ} (hΩ : IsOpen Ω) (hA : IsCompact A)
    (hAΩ : A ⊆ Ω) (hAc : IsPreconnected Aᶜ) {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hGA : ∀ z ∉ A, G z = 0) (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → 𝓕 G ξ = 0) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ Ω) : ∫ z, G z * φ z = 0 := by sorry
