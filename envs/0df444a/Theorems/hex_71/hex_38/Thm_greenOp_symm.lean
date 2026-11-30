-- Prove2me | Theorems.hex_71.hex_38.Thm_greenOp_symm
-- name    : greenOp_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:25.219042+00:00
-- url     : https://prove2.me/theorems/7138feb4-5407-43a2-9e15-eba0a26270e8
-- title:
--   green Op symm: green Op symm
-- statement:
--   Symmetry of the weighted Green operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6897-L6903
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6897-L6903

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

theorem greenOp_symm (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f g : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : ⟪greenOp ha hA f, g⟫_ℝ = ⟪f, greenOp ha hA g⟫_ℝ := by sorry
