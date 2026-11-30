-- Prove2me | Theorems.hex_6b.hex_65.Thm_ae_image_holomorphic
-- name    : ae_image_holomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:38.260665+00:00
-- url     : https://prove2.me/theorems/6b65aa96-fb41-5c66-97e1-d06b8f3e7af7
-- title:
--   ae image holomorphic: ae image holomorphic
-- statement:
--   Null sets are preserved: an a.e. identity on `s` transfers to `G(s)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7237-L7255
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7237-L7255

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem ae_image_holomorphic {s : Set ℂ} {G g : ℂ → ℂ} (hs : MeasurableSet s)
    (hGs : MeasurableSet (G '' s)) (hG : DifferentiableOn ℝ G s) (hgG : ∀ η ∈ s, g (G η) = η) {p q : ℂ → ℝ}
    (h : ∀ᵐ η ∂(volume.restrict s), p (G η) = q η) :
    p =ᵐ[volume.restrict (G '' s)] fun z => q (g z) := by sorry
