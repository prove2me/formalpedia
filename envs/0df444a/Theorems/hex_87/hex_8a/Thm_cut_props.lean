-- Prove2me | Theorems.hex_87.hex_8a.Thm_cut_props
-- name    : cut_props
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:17:28.577134+00:00
-- url     : https://prove2.me/theorems/878a27b7-9a23-5ebf-a144-ae46334effeb
-- title:
--   cut props: cut props
-- statement:
--   Uniform gradient bound for the cut-offs and agreement away from the boundary layer.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L284-L327
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L284-L327

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem cut_props {w : ℂ → ℝ} (hw : DiskNice w) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ 1 / 2 →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun x => cutB t x * w x) z‖ ≤ K) ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ∉ annLayer t →
        fderiv ℝ (fun x => cutB t x * w x) z = fderiv ℝ w z ∧ cutB t z = 1) := by sorry
