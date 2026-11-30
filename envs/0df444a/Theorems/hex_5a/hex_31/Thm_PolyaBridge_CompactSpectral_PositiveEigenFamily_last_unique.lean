-- Prove2me | Theorems.hex_5a.hex_31.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_last_unique
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.last_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:28:21.333705+00:00
-- url     : https://prove2.me/theorems/5a310675-aee4-5ef6-97b6-f9ff7553cc44
-- title:
--   Positive Eigen Family: last unique
-- statement:
--   Ordered values agree across different choices of a truncation of equal size.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4707-L4709
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4707-L4709

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {j : ℕ}

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.last_unique (f g : PositiveEigenFamily T j) (hj : 0 < j) :
    f.values (j - 1) = g.values (j - 1) := by sorry
