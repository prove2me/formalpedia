-- Prove2me | Theorems.hex_8d.hex_17.Thm_Auto_aux_betterInduction_recursive_constant_le_better
-- name    : Auto.aux_betterInduction.recursive_constant_le_better
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:41.464473+00:00
-- url     : https://prove2.me/theorems/8d178cd7-7792-563c-b974-bbd8f78c0cef
-- title:
--   aux better Induction: recursive constant le better
-- statement:
--   The aux better Induction construction uses the recursive constant le better property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5444-L5470
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5444-L5470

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

theorem Auto.aux_betterInduction.recursive_constant_le_better (n : ℕ) :
    ∀ r : ℕ, r ≤ n →
      C_inductPositiveTermsByInduction n r ≤ C_betterInduction (n - r) := by sorry
