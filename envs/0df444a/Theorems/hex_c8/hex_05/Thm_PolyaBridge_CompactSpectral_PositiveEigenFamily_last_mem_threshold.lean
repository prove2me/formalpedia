-- Prove2me | Theorems.hex_c8.hex_05.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_last_mem_threshold
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.last_mem_threshold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:59:23.034222+00:00
-- url     : https://prove2.me/theorems/c80521ad-8e1e-5f57-bb86-7293547d5569
-- title:
--   Positive Eigen Family: last mem threshold
-- statement:
--   The Positive Eigen Family construction uses the last mem threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4690-L4696
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4690-L4696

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

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.last_mem_threshold (f : PositiveEigenFamily T j) (hj : 0 < j) :
    f.values (j - 1) ∈ SpectralThreshold T j := by sorry
