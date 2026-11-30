-- Prove2me | Theorems.hex_6f.hex_30.Thm_greenPot_laplacian
-- name    : greenPot_laplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:17:24.693142+00:00
-- url     : https://prove2.me/theorems/6f308e10-afcf-53d8-b461-4829d99abbd2
-- title:
--   green Pot laplacian: green Pot laplacian
-- statement:
--   **Poisson equation for the Green potential.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6256-L6269
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6256-L6269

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

theorem greenPot_laplacian (hf : BddSupp F M ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {W : Set ℂ}
    (hW : IsOpen W) (hWsub : W ⊆ ball 0 1) (hFW : ContDiffOn ℝ 1 F W) {w : ℂ} (hw : w ∈ W) :
    ContDiffAt ℝ 2 (greenPot F) w ∧ Laplacian.laplacian (greenPot F) w = -F w := by sorry
