-- Prove2me | Theorems.hex_51.hex_46.Thm_posTrace_conj
-- name    : posTrace_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:17:48.062132+00:00
-- url     : https://prove2.me/theorems/51466b86-25ef-54d4-a789-32b2281ea4bb
-- title:
--   pos Trace conj: pos Trace conj
-- statement:
--   The trace is invariant under unitary conjugation.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L927-L931
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L927-L931

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem posTrace_conj {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (A : E →L[ℂ] E) :
    posTrace (M * A * star M) = posTrace A := by sorry
