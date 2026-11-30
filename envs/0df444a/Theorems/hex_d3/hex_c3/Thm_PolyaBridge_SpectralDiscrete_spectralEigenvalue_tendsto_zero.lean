-- Prove2me | Theorems.hex_d3.hex_c3.Thm_PolyaBridge_SpectralDiscrete_spectralEigenvalue_tendsto_zero
-- name    : PolyaBridge.SpectralDiscrete.spectralEigenvalue_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:12.034985+00:00
-- url     : https://prove2.me/theorems/d3c3bf6a-0460-5195-a676-ac3f97f8a326
-- title:
--   Spectral Discrete: spectral Eigenvalue tendsto zero
-- statement:
--   The independently defined positive eigenvalues of a compact, strictly positive
--   operator on an infinite-dimensional real inner-product space tend to zero.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6707-L6716
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6707-L6716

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
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite

theorem PolyaBridge.SpectralDiscrete.spectralEigenvalue_tendsto_zero :
    Tendsto (CompactSpectral.spectralEigenvalue T) atTop (𝓝 (0 : ℝ)) := by sorry
