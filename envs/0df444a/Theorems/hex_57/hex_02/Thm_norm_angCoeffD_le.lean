-- Prove2me | Theorems.hex_57.hex_02.Thm_norm_angCoeffD_le
-- name    : norm_angCoeffD_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:42.847326+00:00
-- url     : https://prove2.me/theorems/57027146-8fd0-55c4-bfe5-fe1ebd23a5c4
-- title:
--   norm ang Coeff D le: norm ang Coeff D le
-- statement:
--   The norm ang Coeff D le construction uses the norm ang Coeff D le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2108-L2115
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2108-L2115

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_angCoeffD_le {g : ℂ → ℂ} {R' M : ℝ}
    (h : ∀ z ∈ closedBall (0 : ℂ) R', ‖fderiv ℝ g z‖ ≤ M) (n : ℤ) {ρ : ℝ} (hρ : |ρ| ≤ R') :
    ‖angCoeffD g n ρ‖ ≤ M := by sorry
