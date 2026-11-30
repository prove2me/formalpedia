-- Prove2me | Theorems.hex_95.hex_04.Thm_Auto_caseOne_distance_sqrt_lam_q
-- name    : Auto.caseOne_distance_sqrt_lam_q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:53:10.301196+00:00
-- url     : https://prove2.me/theorems/95044ad6-5bef-50b2-89f1-73c1f5671b79
-- title:
--   Auto: case One distance sqrt lam q
-- statement:
--   The orientation-one M₁ slot has the same uniform distance budget.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5243-L5272
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5243-L5272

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

theorem Auto.caseOne_distance_sqrt_lam_q {a q lam : ℤ → ℝ} {d h : ℕ}
    (hq : WithinSequenceDistance a q d)
    (hlam : WithinSequenceDistance a lam (d + h)) (hlam_mem : SpacedSequence lam)
    (hone : 1 ≤ h) :
    SequenceDistance (fun j => Real.sqrt 2 * lam j) q ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by sorry
