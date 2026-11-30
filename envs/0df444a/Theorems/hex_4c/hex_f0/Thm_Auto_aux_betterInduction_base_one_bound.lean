-- Prove2me | Theorems.hex_4c.hex_f0.Thm_Auto_aux_betterInduction_base_one_bound
-- name    : Auto.aux_betterInduction.base_one_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:32.386522+00:00
-- url     : https://prove2.me/theorems/4cf030a9-9174-53b6-9e17-b893b86e82cb
-- title:
--   aux better Induction: base one bound
-- statement:
--   The aux better Induction construction uses the base one bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5350-L5378
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5350-L5378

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

theorem Auto.aux_betterInduction.base_one_bound (k : ℕ) :
    (2 : ℝ) + (k : ℝ) * (2 : ℝ) ^ (10 : ℕ) *
        C_inductPositiveTermsImplyIncreaseData * ((k + 3 : ℕ) : ℝ) ≤
      C_betterInduction k := by sorry
