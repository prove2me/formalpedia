-- Prove2me | Theorems.hex_9d.hex_99.Thm_contDiffAt_reflPot_of_ne
-- name    : contDiffAt_reflPot_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:06.623567+00:00
-- url     : https://prove2.me/theorems/9d999e18-d991-45ad-b7aa-af018e6f7cec
-- title:
--   cont Diff At refl Pot of ne: cont Diff At refl Pot of ne
-- statement:
--   The cont Diff At refl Pot of ne construction uses the cont Diff At refl Pot of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6217-L6229
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6217-L6229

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

theorem contDiffAt_reflPot_of_ne (hf : BddSupp F M ρ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (reflPot F) w := by sorry
