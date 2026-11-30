-- Prove2me | Theorems.hex_a0.hex_d0.Thm_PolyaBridge_CompactSpectral_exists_eigenvector_at_spectralEigenvalue
-- name    : PolyaBridge.CompactSpectral.exists_eigenvector_at_spectralEigenvalue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:28.999199+00:00
-- url     : https://prove2.me/theorems/a0d0a8e3-53cc-5e98-948d-e773f76c75ff
-- title:
--   Compact Spectral: exists eigenvector at spectral Eigenvalue
-- statement:
--   The Compact Spectral construction uses the exists eigenvector at spectral Eigenvalue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4767-L4777
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4767-L4777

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

theorem PolyaBridge.CompactSpectral.exists_eigenvector_at_spectralEigenvalue {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) {j : ℕ} (hj : 0 < j) :
    ∃ x : H, ‖x‖ = 1 ∧ T x = spectralEigenvalue T j • x := by sorry
