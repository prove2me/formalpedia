-- Prove2me | Theorems.hex_60.hex_87.Thm_PolyaBridge_CompactSpectral_norm_sq_sum_orthonormal
-- name    : PolyaBridge.CompactSpectral.norm_sq_sum_orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:19.802402+00:00
-- url     : https://prove2.me/theorems/6087ecfa-0bec-46fb-ab7e-47272c7fe2d5
-- title:
--   Compact Spectral: norm sq sum orthonormal
-- statement:
--   The norm of a linear combination of orthonormal real vectors.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4618-L4623
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4618-L4623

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

theorem PolyaBridge.CompactSpectral.norm_sq_sum_orthonormal {n : ℕ} {g : Fin n → H} (hg : Orthonormal ℝ g)
    (c : Fin n → ℝ) : ‖∑ i, c i • g i‖ ^ 2 = ∑ i, c i ^ 2 := by sorry
