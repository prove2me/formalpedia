-- Prove2me | Theorems.hex_d9.hex_c6.Thm_greenPotD_diff_le
-- name    : greenPotD_diff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:27:24.336936+00:00
-- url     : https://prove2.me/theorems/d9c6e4b6-cc70-50b7-924a-cfe3bc16e538
-- title:
--   green Pot D diff le: green Pot D diff le
-- statement:
--   The green Pot D diff le construction uses the green Pot D diff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1039-L1050
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1039-L1050

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem greenPotD_diff_le {h : ℂ → ℝ} (hh : MemLp h 2 (volume.restrict (ball (0 : ℂ) 1))) {w w₀ : ℂ} (hw : ‖w‖ ≤ 1)
    (hw₀ : ‖w₀‖ ≤ 1) :
    |greenPotD h w - greenPotD h w₀| ≤
      √(∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreen w₀ η) ^ 2) *
        √(∫ η in ball (0 : ℂ) 1, h η ^ 2) := by sorry
