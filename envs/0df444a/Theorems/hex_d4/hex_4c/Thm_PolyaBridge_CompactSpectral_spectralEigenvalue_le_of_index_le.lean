-- Prove2me | Theorems.hex_d4.hex_4c.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_le_of_index_le
-- name    : PolyaBridge.CompactSpectral.spectralEigenvalue_le_of_index_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:27.201001+00:00
-- url     : https://prove2.me/theorems/d44c1f2a-5a60-5d6b-ab30-3ab55b09a5b9
-- title:
--   Compact Spectral: spectral Eigenvalue le of index le
-- statement:
--   The Compact Spectral construction uses the spectral Eigenvalue le of index le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4753-L4765
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4753-L4765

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

theorem PolyaBridge.CompactSpectral.spectralEigenvalue_le_of_index_le {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    spectralEigenvalue T k ≤ spectralEigenvalue T j := by sorry
