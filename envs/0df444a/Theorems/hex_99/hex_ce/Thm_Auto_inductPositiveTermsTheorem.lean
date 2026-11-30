-- Prove2me | Theorems.hex_99.hex_ce.Thm_Auto_inductPositiveTermsTheorem
-- name    : Auto.inductPositiveTermsTheorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:47.251597+00:00
-- url     : https://prove2.me/theorems/99cef595-bdaf-52e6-b09b-5ae242880f2d
-- title:
--   Auto: induct Positive Terms Theorem
-- statement:
--   **Theorem.**
--
--   $\mathrm{InductPositiveTerms}(2,C_{\text{induct positive terms theorem}})$ holds, where
--
--   $$
--   C_{\text{induct positive terms theorem}}
--   =
--   \bigl(2^{17}(C_{\text{Gaussian domination, combined},2}C_{\text{induct positive terms imply increase
--   data}})^{1/2}+2^{1/2}\bigr)^2.
--   $$
--
--   See also `Auto.betterInduction`,
--   `Auto.inductPositiveTermsByInduction`,
--   `Auto.gaussianDominationCombined`, and
--   `Auto.inductPositiveTerms_implies_increaseData`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5520-L5552
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5520-L5552

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.inductPositiveTermsTheorem (n : ℕ) (hn : 2 ≤ n) :
    InductPositiveTerms n 2 C_inductPositiveTermsTheorem (by omega) hn
      aux_one_le_C_inductPositiveTermsTheorem := by sorry
