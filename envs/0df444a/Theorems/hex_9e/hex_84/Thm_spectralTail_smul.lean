-- Prove2me | Theorems.hex_9e.hex_84.Thm_spectralTail_smul
-- name    : spectralTail_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:47:14.474142+00:00
-- url     : https://prove2.me/theorems/9e849ce5-57d8-4baf-a6eb-a7a193771002
-- title:
--   spectral Tail smul: spectral Tail smul
-- statement:
--   Positive homogeneity `τ_m(cA) = c τ_m(A)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L291-L294
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L291-L294

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem spectralTail_smul (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) :
    spectralTail m ((c : ℂ) • A) = ENNReal.ofReal c * spectralTail m A := by sorry
