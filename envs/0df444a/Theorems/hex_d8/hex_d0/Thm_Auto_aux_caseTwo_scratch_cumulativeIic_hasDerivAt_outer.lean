-- Prove2me | Theorems.hex_d8.hex_d0.Thm_Auto_aux_caseTwo_scratch_cumulativeIic_hasDerivAt_outer
-- name    : Auto.aux_caseTwo.scratch_cumulativeIic_hasDerivAt_outer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:14:25.006516+00:00
-- url     : https://prove2.me/theorems/d8d047e7-9220-56a2-b42d-31741dfffb3c
-- title:
--   aux case Two: scratch cumulative Iic has Deriv At outer
-- statement:
--   The aux case Two construction uses the scratch cumulative Iic has Deriv At outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9257-L9277
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9257-L9277

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_cumulativeIic_hasDerivAt_outer {rho : ℝ → ℝ}
    (hcont : Continuous rho) (hint : Integrable rho) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ q in Set.Iic y, rho q) (rho x) x := by sorry
