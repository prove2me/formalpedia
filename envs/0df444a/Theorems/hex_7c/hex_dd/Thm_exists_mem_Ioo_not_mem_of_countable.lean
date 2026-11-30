-- Prove2me | Theorems.hex_7c.hex_dd.Thm_exists_mem_Ioo_not_mem_of_countable
-- name    : exists_mem_Ioo_not_mem_of_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:37.650335+00:00
-- url     : https://prove2.me/theorems/7cdd4400-27fc-518a-85c2-33d0b00b1692
-- title:
--   exists mem Ioo not mem of countable: exists mem Ioo not mem of countable
-- statement:
--   Every nonempty open interval contains a point outside a given countable set.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6699-L6702
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6699-L6702

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory

theorem exists_mem_Ioo_not_mem_of_countable {S : Set ℝ} (hS : S.Countable) {x y : ℝ}
    (hxy : x < y) : ∃ t ∈ Ioo x y, t ∉ S := by sorry
