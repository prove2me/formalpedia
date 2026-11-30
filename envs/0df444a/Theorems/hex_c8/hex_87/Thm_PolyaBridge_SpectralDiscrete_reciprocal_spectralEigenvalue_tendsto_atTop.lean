-- Prove2me | Theorems.hex_c8.hex_87.Thm_PolyaBridge_SpectralDiscrete_reciprocal_spectralEigenvalue_tendsto_atTop
-- name    : PolyaBridge.SpectralDiscrete.reciprocal_spectralEigenvalue_tendsto_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:10:07.128049+00:00
-- url     : https://prove2.me/theorems/c887ea53-f3a9-5208-a35c-fad655e97bd5
-- title:
--   Spectral Discrete: reciprocal spectral Eigenvalue tendsto at Top
-- statement:
--   The Spectral Discrete construction uses the reciprocal spectral Eigenvalue tendsto at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6726-L6729
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6726-L6729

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

theorem PolyaBridge.SpectralDiscrete.reciprocal_spectralEigenvalue_tendsto_atTop :
    Tendsto (fun j => (CompactSpectral.spectralEigenvalue T j)⁻¹) atTop atTop := by sorry
