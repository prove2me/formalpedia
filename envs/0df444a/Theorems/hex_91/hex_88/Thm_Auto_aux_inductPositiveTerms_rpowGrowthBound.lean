-- Prove2me | Theorems.hex_91.hex_88.Thm_Auto_aux_inductPositiveTerms_rpowGrowthBound
-- name    : Auto.aux_inductPositiveTerms.rpowGrowthBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:52.247074+00:00
-- url     : https://prove2.me/theorems/91882895-e857-4cfc-89ce-001879a5fc18
-- title:
--   aux induct Positive Terms: rpow Growth Bound
-- statement:
--   The aux induct Positive Terms construction uses the rpow Growth Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1611-L1651
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1611-L1651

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
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.rpowGrowthBound (A D h q a : ℝ)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    (A * (D + h + q)) ^ a ≤
      A ^ (2 : ℕ) * D ^ a * (1 + h) ^ (2 : ℕ) * (1 + q) ^ (2 : ℕ) := by sorry
