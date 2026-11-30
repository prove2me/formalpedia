-- Prove2me | Theorems.hex_64.hex_71.Thm_continuous_fderiv_polar_comp
-- name    : continuous_fderiv_polar_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:44:03.039967+00:00
-- url     : https://prove2.me/theorems/6471770c-8701-55c3-9ccd-eb3aaeb532e4
-- title:
--   continuous fderiv polar comp: continuous fderiv polar comp
-- statement:
--   The continuous fderiv polar comp construction uses the continuous fderiv polar comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1719-L1721
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1719-L1721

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

theorem continuous_fderiv_polar_comp (hψ : IsHelmholtzOn k ψ (ball 0 R)) {ρ : ℝ} (hρ : |ρ| < R) :
    Continuous fun θ : ℝ => fderiv ℝ ψ ((ρ : ℂ) * cexp (θ * I)) := by sorry
