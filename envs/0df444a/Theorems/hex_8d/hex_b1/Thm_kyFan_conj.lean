-- Prove2me | Theorems.hex_8d.hex_b1.Thm_kyFan_conj
-- name    : kyFan_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:17:49.68047+00:00
-- url     : https://prove2.me/theorems/8db16168-686b-5d97-82ca-e0cfc68d56d7
-- title:
--   ky Fan conj: ky Fan conj
-- statement:
--   The Ky Fan partial traces are invariant under unitary conjugation.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L934-L938
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L934-L938

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem kyFan_conj {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (m : ℕ) (A : E →L[ℂ] E) :
    kyFan m (M * A * star M) = kyFan m A := by sorry
