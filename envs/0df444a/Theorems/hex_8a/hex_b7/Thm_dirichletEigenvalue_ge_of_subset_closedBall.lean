-- Prove2me | Theorems.hex_8a.hex_b7.Thm_dirichletEigenvalue_ge_of_subset_closedBall
-- name    : dirichletEigenvalue_ge_of_subset_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:41:16.39244+00:00
-- url     : https://prove2.me/theorems/8ab73f2e-e912-54f2-a7dc-64c66c70c9fb
-- title:
--   dirichlet Eigenvalue ge of subset closed Ball: dirichlet Eigenvalue ge of subset closed Ball
-- statement:
--   `λ_j(Ω) ≥ 1/(4ρ²)` for `Ω ⊆ closedBall c ρ` and `j ≥ 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2917-L2949
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2917-L2949

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology

theorem dirichletEigenvalue_ge_of_subset_closedBall (Ω : Set ℂ) (c : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hΩ : Ω ⊆ closedBall c ρ) {j : ℕ} (hj : 1 ≤ j) :
    ENNReal.ofReal (1 / (4 * ρ ^ 2)) ≤ dirichletEigenvalue Ω j := by sorry
