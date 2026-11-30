-- Prove2me | Theorems.hex_79.hex_30.Thm_Auto_aux_diagonalBand_mono
-- name    : Auto.aux_diagonalBand_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:09.966289+00:00
-- url     : https://prove2.me/theorems/79306201-71ca-5b9d-a4ea-76f7f715851f
-- title:
--   Auto: aux diagonal Band mono
-- statement:
--   This auxiliary monotonicity lemma is used to enlarge the summation bound
--   in `DiagonalBand` when composing the main induction implications.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1041-L1049
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1041-L1049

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

theorem Auto.aux_diagonalBand_mono {n k : ℕ} {C D : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) (hD : 1 ≤ D) (hCD : C ≤ D) :
    DiagonalBand n k C hk hkn hC →
      DiagonalBand n k D hk hkn hD := by sorry
