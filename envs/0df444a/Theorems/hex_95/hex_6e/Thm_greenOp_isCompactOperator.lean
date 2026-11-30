-- Prove2me | Theorems.hex_95.hex_6e.Thm_greenOp_isCompactOperator
-- name    : greenOp_isCompactOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:59.851813+00:00
-- url     : https://prove2.me/theorems/956e68fa-82c3-513e-9246-97ddbaa5a722
-- title:
--   green Op is Compact Operator: green Op is Compact Operator
-- statement:
--   **Compactness of the weighted Green operator.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1128-L1195
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1128-L1195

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

theorem greenOp_isCompactOperator (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) :
    IsCompactOperator (greenOp ha hA) := by sorry
