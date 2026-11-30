-- Prove2me | Theorems.hex_c0.hex_f8.Thm_Auto_aux_inductPositiveTerms_gaussianWeight_prefix_le
-- name    : Auto.aux_inductPositiveTerms.gaussianWeight_prefix_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:49.734157+00:00
-- url     : https://prove2.me/theorems/c0f8fa4c-7e18-5fd9-93bf-5d7802eb0401
-- title:
--   aux induct Positive Terms: gaussian Weight prefix le
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Weight prefix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1933-L1954
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1933-L1954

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

theorem Auto.aux_inductPositiveTerms.gaussianWeight_prefix_le (N : ℕ) :
    (∑ r ∈ Finset.range N,
      aux_gaussianDominationWeight (finTwoNatEnum r) *
        (1 + (aux_natPairWeight (finTwoNatEnum r) : ℝ)) ^ (2 : ℕ)) ≤
      (2 : ℝ) ^ (10 : ℕ) := by sorry
