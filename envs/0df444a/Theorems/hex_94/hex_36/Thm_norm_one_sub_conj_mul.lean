-- Prove2me | Theorems.hex_94.hex_36.Thm_norm_one_sub_conj_mul
-- name    : norm_one_sub_conj_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:46.035624+00:00
-- url     : https://prove2.me/theorems/94366916-2a9d-5aa8-b0da-70092e46f47b
-- title:
--   norm one sub conj mul: norm one sub conj mul
-- statement:
--   The norm one sub conj mul construction uses the norm one sub conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6167-L6174
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6167-L6174

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}

theorem norm_one_sub_conj_mul {w : ℂ} (hw : w ≠ 0) (η : ℂ) :
    ‖1 - conj η * w‖ = ‖w‖ * ‖(conj w)⁻¹ - η‖ := by sorry
