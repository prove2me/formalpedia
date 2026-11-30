-- Prove2me | Theorems.hex_d1.hex_3f.Thm_ofReal_le_spectralTail
-- name    : ofReal_le_spectralTail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:17:54.259116+00:00
-- url     : https://prove2.me/theorems/d13f35fd-bb64-5247-aeb1-b05b13f8bbaf
-- title:
--   of Real le spectral Tail: of Real le spectral Tail
-- statement:
--   **Lower bound for spectral tails.** If `re ⟪z, A z⟫ ≥ δ` for all unit vectors `z` of a
--   finite-dimensional subspace of dimension `> m`, then `τ_m(A) ≥ δ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L997-L1023
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L997-L1023

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem ofReal_le_spectralTail {m : ℕ} {A : E →L[ℂ] E} {V : Submodule ℂ E}
    [FiniteDimensional ℂ V] (hV : m < Module.finrank ℂ V) {δ : ℝ}
    (hδ : ∀ z ∈ V, ‖z‖ = 1 → δ ≤ RCLike.re ⟪z, A z⟫_ℂ) :
    ENNReal.ofReal δ ≤ spectralTail m A := by sorry
