-- Prove2me | Theorems.hex_6a.hex_3a.Thm_e0_apply
-- name    : e0_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:07.593282+00:00
-- url     : https://prove2.me/theorems/6a3a50a8-6067-55ac-964d-ee8e71249e3b
-- title:
--   e0 apply: e0 apply
-- statement:
--   The vector `e₀ = (1, 0, 0, …)` acts as the `0`-th coordinate.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8922-L8923
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8922-L8923

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem e0_apply (n : ℕ) : e0 n = if n = 0 then 1 else 0 := by sorry
