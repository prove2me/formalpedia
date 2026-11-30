-- Prove2me | Theorems.hex_b1.hex_4a.Thm_diagSum_le_add
-- name    : diagSum_le_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:42:38.646991+00:00
-- url     : https://prove2.me/theorems/b14a33d6-6e50-5764-91dd-c4480af9fe55
-- title:
--   diag Sum le add: diag Sum le add
-- statement:
--   The diag Sum le add construction uses the diag Sum le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L301-L316
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L301-L316

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem diagSum_le_add (A B : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) :
    diagSum A v ≤ diagSum B v + ∑ i, ‖⟪v i, (A - B) (v i)⟫_ℂ‖ₑ := by sorry
