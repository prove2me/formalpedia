-- Prove2me | Theorems.hex_7c.hex_3d.Thm_IsHelmholtzOn_hasFDerivAt_fderiv
-- name    : IsHelmholtzOn.hasFDerivAt_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:02:51.368746+00:00
-- url     : https://prove2.me/theorems/7c3d3420-0494-4edc-85e1-7061b39dc554
-- title:
--   Is Helmholtz On: has FDeriv At fderiv
-- statement:
--   The Is Helmholtz On construction uses the has FDeriv At fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1657-L1661
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1657-L1661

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

theorem IsHelmholtzOn.hasFDerivAt_fderiv (hψ : IsHelmholtzOn k ψ (ball 0 R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z) z := by sorry
