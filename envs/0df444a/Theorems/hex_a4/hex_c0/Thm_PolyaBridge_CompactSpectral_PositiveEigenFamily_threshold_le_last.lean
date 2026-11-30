-- Prove2me | Theorems.hex_a4.hex_c0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_threshold_le_last
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.threshold_le_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:17.142935+00:00
-- url     : https://prove2.me/theorems/a4c05a4a-da14-5c03-b42e-f3bbf3111205
-- title:
--   Positive Eigen Family: threshold le last
-- statement:
--   The last successive maximizer bounds every `j`-vector spectral threshold.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4655-L4688
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4655-L4688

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

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.threshold_le_last (f : PositiveEigenFamily T j) (hj : 0 < j)
    {s : ℝ} (hs : s ∈ SpectralThreshold T j) : s ≤ f.values (j - 1) := by sorry
