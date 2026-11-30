-- Prove2me | Theorems.hex_6c.hex_3c.Thm_DirichletBridge_norm_inclusion_dilationH01
-- name    : DirichletBridge.norm_inclusion_dilationH01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:34.244295+00:00
-- url     : https://prove2.me/theorems/6c3ced19-1612-5532-80c4-b5808b27d953
-- title:
--   Dirichlet Bridge: norm inclusion dilation H01
-- statement:
--   The Dirichlet Bridge construction uses the norm inclusion dilation H01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6417-L6422
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6417-L6422

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.norm_inclusion_dilationH01 (Ω : Set ℂ) (hOpen : IsOpen Ω)
    (R : ℝ) (hR : 0 < R) (hΩ : Ω ⊆ ball (0 : ℂ) R) (u : H01 Ω) :
    ‖inclusion Ω u‖ = R * ‖inclusion unitDisk (dilationH01 Ω R hR hΩ u)‖ := by sorry
