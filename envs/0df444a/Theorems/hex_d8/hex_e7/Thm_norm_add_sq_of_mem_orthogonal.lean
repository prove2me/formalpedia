-- Prove2me | Theorems.hex_d8.hex_e7.Thm_norm_add_sq_of_mem_orthogonal
-- name    : norm_add_sq_of_mem_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:19:56.534194+00:00
-- url     : https://prove2.me/theorems/d8e7870b-7a3c-5c5f-8334-fe939a870081
-- title:
--   norm add sq of mem orthogonal: norm add sq of mem orthogonal
-- statement:
--   Pythagoras for an orthogonal pair `a ∈ K`, `b ∈ Kᗮ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3442-L3447
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3442-L3447

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem norm_add_sq_of_mem_orthogonal {K : Submodule ℂ E} {a b : E} (ha : a ∈ K)
    (hb : b ∈ Kᗮ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by sorry
