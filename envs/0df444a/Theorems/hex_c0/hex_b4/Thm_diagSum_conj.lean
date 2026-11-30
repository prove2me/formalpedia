-- Prove2me | Theorems.hex_c0.hex_b4.Thm_diagSum_conj
-- name    : diagSum_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:52:19.635971+00:00
-- url     : https://prove2.me/theorems/c0b4a96a-607d-52ce-a071-99b360e64bfa
-- title:
--   diag Sum conj: diag Sum conj
-- statement:
--   The diag Sum conj construction uses the diag Sum conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L888-L894
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L888-L894

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem diagSum_conj (M A : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) :
    diagSum (M * A * star M) v = diagSum A (fun i => star M (v i)) := by sorry
