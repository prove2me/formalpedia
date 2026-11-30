-- Prove2me | Theorems.hex_58.hex_53.Thm_DirichletBridge_inclusion_compact_of_bounded
-- name    : DirichletBridge.inclusion_compact_of_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:23.798265+00:00
-- url     : https://prove2.me/theorems/58533665-3588-5d10-b462-b532333fc664
-- title:
--   Dirichlet Bridge: inclusion compact of bounded
-- statement:
--   Rellich compactness for every bounded open planar domain, obtained from
--   the disk by an explicit dilation. No boundary regularity is required.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6436-L6439
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6436-L6439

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

theorem DirichletBridge.inclusion_compact_of_bounded (Ω : Set ℂ) (hOpen : IsOpen Ω)
    (hBound : Bornology.IsBounded Ω) : IsCompactOperator (inclusion Ω) := by sorry
