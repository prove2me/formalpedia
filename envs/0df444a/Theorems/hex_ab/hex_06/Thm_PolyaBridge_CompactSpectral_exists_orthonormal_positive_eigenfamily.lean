-- Prove2me | Theorems.hex_ab.hex_06.Thm_PolyaBridge_CompactSpectral_exists_orthonormal_positive_eigenfamily
-- name    : PolyaBridge.CompactSpectral.exists_orthonormal_positive_eigenfamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:27:59.627326+00:00
-- url     : https://prove2.me/theorems/ab06b8b0-70dd-595a-883f-5336e21a6515
-- title:
--   Compact Spectral: exists orthonormal positive eigenfamily
-- statement:
--   The truncation has genuinely orthonormal eigenvectors and decreasing positive
--   eigenvalues. This theorem does not assert compatibility between different truncations.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4592-L4600
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4592-L4600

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

theorem PolyaBridge.CompactSpectral.exists_orthonormal_positive_eigenfamily {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) (n : ℕ) :
    ∃ f : PositiveEigenFamily T n,
      Orthonormal ℝ (fun i : Fin n => f.vectors i) ∧ AntitoneOn f.values (Iio n) := by sorry
