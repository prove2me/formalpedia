-- Prove2me | Theorems.hex_b0.hex_09.Thm_spectralTail_conj
-- name    : spectralTail_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:17:52.473345+00:00
-- url     : https://prove2.me/theorems/b00997eb-71c5-5c22-ab7e-ee0613cc2b81
-- title:
--   spectral Tail conj: spectral Tail conj
-- statement:
--   The spectral tails are invariant under unitary conjugation.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L941-L943
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L941-L943

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem spectralTail_conj {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (m : ℕ)
    (A : E →L[ℂ] E) : spectralTail m (M * A * star M) = spectralTail m A := by sorry
