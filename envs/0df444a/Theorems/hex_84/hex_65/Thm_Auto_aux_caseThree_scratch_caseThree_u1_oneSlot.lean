-- Prove2me | Theorems.hex_84.hex_65.Thm_Auto_aux_caseThree_scratch_caseThree_u1_oneSlot
-- name    : Auto.aux_caseThree.scratch_caseThree_u1_oneSlot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:30:37.33843+00:00
-- url     : https://prove2.me/theorems/846597de-9416-56ed-b569-2c0b6bb577ac
-- title:
--   aux case Three: scratch case Three u1 one Slot
-- statement:
--   The central-band orientation-one occurrence uses the maximum of its scale and the
--   first H-package scale, at a harmless factor two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12220-L12321
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12220-L12321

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
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_u1_oneSlot (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1)) ≤
      2 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (max lam t0) (Real.sqrt 2 * w0) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1) := by sorry
