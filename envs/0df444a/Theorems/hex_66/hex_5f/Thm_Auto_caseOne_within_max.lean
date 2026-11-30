-- Prove2me | Theorems.hex_66.hex_5f.Thm_Auto_caseOne_within_max
-- name    : Auto.caseOne_within_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:51:01.510781+00:00
-- url     : https://prove2.me/theorems/665f0a48-d719-423c-bde2-8e11bbf03773
-- title:
--   Auto: case One within max
-- statement:
--   The Auto construction uses the case One within max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5103-L5109
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5103-L5109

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

theorem Auto.caseOne_within_max {a q₀ q₁ : ℤ → ℝ} {d : ℕ}
    (hq₀ : WithinSequenceDistance a q₀ d) (hq₁ : WithinSequenceDistance a q₁ d) :
    WithinSequenceDistance a (fun j => max (q₀ j) (q₁ j)) d := by sorry
