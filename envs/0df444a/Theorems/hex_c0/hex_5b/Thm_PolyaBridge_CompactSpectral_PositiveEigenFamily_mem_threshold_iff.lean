-- Prove2me | Theorems.hex_c0.hex_5b.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_mem_threshold_iff
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.mem_threshold_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:24.609257+00:00
-- url     : https://prove2.me/theorems/c05b9ab8-9cb4-5ef0-97eb-1c0c086bd02f
-- title:
--   Positive Eigen Family: mem threshold iff
-- statement:
--   The Positive Eigen Family construction uses the mem threshold iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4716-L4727
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4716-L4727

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

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.mem_threshold_iff (f : PositiveEigenFamily T j) (hj : 0 < j) {s : ℝ} :
    s ∈ SpectralThreshold T j ↔ 0 < s ∧ s ≤ spectralEigenvalue T j := by sorry
