-- Prove2me | Theorems.hex_bd.hex_a1.Thm_summable_int_tail
-- name    : summable_int_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:01.20247+00:00
-- url     : https://prove2.me/theorems/bda1ebc9-ca40-5aab-bebc-1fd790dbbe19
-- title:
--   summable int tail: summable int tail
-- statement:
--   The summable int tail construction uses the summable int tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2214-L2220
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2214-L2220

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem summable_int_tail (N : ℕ) :
    Summable fun m : ℤ => if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0 := by sorry
