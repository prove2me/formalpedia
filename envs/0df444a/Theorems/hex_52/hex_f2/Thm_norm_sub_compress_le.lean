-- Prove2me | Theorems.hex_52.hex_f2.Thm_norm_sub_compress_le
-- name    : norm_sub_compress_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:32.534667+00:00
-- url     : https://prove2.me/theorems/52f2ffb1-361a-5bb7-9abd-e071d1714431
-- title:
--   norm sub compress le: norm sub compress le
-- statement:
--   **Compression estimate.** If `⟪y, A y⟫ ≤ ε ‖y‖²` on `K^⊥`, then
--   `‖A - P A P‖ ≤ 2 √(ε ‖A‖)` for the orthogonal projection `P` onto `K`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3085-L3138
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3085-L3138

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sub_compress_le [CompleteSpace E] {A : E →L[ℂ] E} (hA : A.IsPositive)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ε : ℝ} (hε : 0 ≤ ε)
    (htail : ∀ y ∈ Kᗮ, RCLike.re ⟪y, A y⟫_ℂ ≤ ε * ‖y‖ ^ 2) :
    ‖A - K.starProjection * A * K.starProjection‖ ≤ 2 * Real.sqrt (ε * ‖A‖) := by sorry
