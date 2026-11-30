-- Prove2me | Theorems.hex_73.hex_94.Thm_reflPot_eq_of_ne
-- name    : reflPot_eq_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:29.200219+00:00
-- url     : https://prove2.me/theorems/7394a950-b4f0-5e6c-8782-73d8da8e6d5c
-- title:
--   refl Pot eq of ne: refl Pot eq of ne
-- statement:
--   The refl Pot eq of ne construction uses the refl Pot eq of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6196-L6200
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6196-L6200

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

theorem reflPot_eq_of_ne (hf : BddSupp F M ρ) {w : ℂ} (hw : w ≠ 0) :
    reflPot F w = Real.log ‖w‖ * (∫ η, F η) + logPot F ((conj w)⁻¹) := by sorry
