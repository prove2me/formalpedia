-- Prove2me | Theorems.hex_52.hex_bc.Thm_enorm_sq_eq_ofReal
-- name    : enorm_sq_eq_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:05.267881+00:00
-- url     : https://prove2.me/theorems/52bc9c73-e88b-4548-95e3-4e73b26044f2
-- title:
--   enorm sq eq of Real: enorm sq eq of Real
-- statement:
--   The enorm sq eq of Real construction uses the enorm sq eq of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8922-L8923
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8922-L8923

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem enorm_sq_eq_ofReal (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by sorry
