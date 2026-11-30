-- Prove2me | Theorems.hex_ae.hex_ca.Thm_greenPot_contDiff
-- name    : greenPot_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:33.63814+00:00
-- url     : https://prove2.me/theorems/aeca6921-9dcf-5de2-9c8d-d11d8dcb45ef
-- title:
--   green Pot cont Diff: green Pot cont Diff
-- statement:
--   **The Green potential is `C¹`.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6232-L6240
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6232-L6240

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

theorem greenPot_contDiff (hf : BddSupp F M ρ) (hρ0 : 0 ≤ ρ) :
    ContDiff ℝ 1 (greenPot F) := by sorry
