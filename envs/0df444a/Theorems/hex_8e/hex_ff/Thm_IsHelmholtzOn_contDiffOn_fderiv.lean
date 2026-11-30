-- Prove2me | Theorems.hex_8e.hex_ff.Thm_IsHelmholtzOn_contDiffOn_fderiv
-- name    : IsHelmholtzOn.contDiffOn_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:01:30.880538+00:00
-- url     : https://prove2.me/theorems/8effeeb9-c96e-5d7f-9721-8a4d811a9794
-- title:
--   Is Helmholtz On: cont Diff On fderiv
-- statement:
--   The Is Helmholtz On construction uses the cont Diff On fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1649-L1651
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1649-L1651

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem IsHelmholtzOn.contDiffOn_fderiv (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContDiffOn ℝ 1 (fderiv ℝ ψ) (ball 0 R) := by sorry
