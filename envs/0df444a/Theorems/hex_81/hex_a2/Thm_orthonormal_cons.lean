-- Prove2me | Theorems.hex_81.hex_a2.Thm_orthonormal_cons
-- name    : orthonormal_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:56:05.620729+00:00
-- url     : https://prove2.me/theorems/81a24e9f-bb05-5fbd-a76d-03a3e1cd2638
-- title:
--   orthonormal cons: orthonormal cons
-- statement:
--   The orthonormal cons construction uses the orthonormal cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L983-L992
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L983-L992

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

theorem orthonormal_cons {n : ℕ} {v : Fin n → E} (hv : Orthonormal ℂ v) {z : E} (hz : ‖z‖ = 1)
    (hzv : ∀ i, ⟪v i, z⟫_ℂ = 0) : Orthonormal ℂ (Fin.cons z v : Fin (n + 1) → E) := by sorry
