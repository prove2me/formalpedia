-- Prove2me | Theorems.hex_73.hex_cb.Thm_Auto_aux_betterInduction_recursive_step_bound
-- name    : Auto.aux_betterInduction.recursive_step_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:37.74111+00:00
-- url     : https://prove2.me/theorems/73cb7a1f-89bc-5984-8348-eb3e4868446c
-- title:
--   aux better Induction: recursive step bound
-- statement:
--   The aux better Induction construction uses the recursive step bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5380-L5442
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5380-L5442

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
open Auto.aux_betterInduction

theorem Auto.aux_betterInduction.recursive_step_bound (k : ℕ) {C : ℝ}
    (hC : C ≤ C_betterInduction (k + 1)) :
    (2 : ℝ) + (k : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
        Real.sqrt C_gaussianDominationCombined *
        Real.sqrt (C_inductPositiveTermsImplyIncreaseData * C) ≤
      C_betterInduction k := by sorry
