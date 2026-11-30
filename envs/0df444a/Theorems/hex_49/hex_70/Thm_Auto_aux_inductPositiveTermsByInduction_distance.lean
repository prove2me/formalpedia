-- Prove2me | Theorems.hex_49.hex_70.Thm_Auto_aux_inductPositiveTermsByInduction_distance
-- name    : Auto.aux_inductPositiveTermsByInduction.distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:14.359787+00:00
-- url     : https://prove2.me/theorems/497047ca-5b2f-571c-b039-4da836b955aa
-- title:
--   aux induct Positive Terms By Induction: distance
-- statement:
--   The aux induct Positive Terms By Induction construction uses the distance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5114-L5225
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L5114-L5225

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
open Auto.aux_inductPositiveTermsByInduction

theorem Auto.aux_inductPositiveTermsByInduction.distance (n : ℕ) (hn : 1 ≤ n) :
    ∀ r : ℕ, ∀ _hr : r < n,
      InductPositiveTerms n (n - r) (C_inductPositiveTermsByInduction n r)
        (by omega) (by omega)
        (aux_one_le_C_inductPositiveTermsByInduction n r) := by sorry
