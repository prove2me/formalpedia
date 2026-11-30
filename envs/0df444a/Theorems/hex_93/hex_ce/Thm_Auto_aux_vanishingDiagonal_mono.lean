-- Prove2me | Theorems.hex_93.hex_ce.Thm_Auto_aux_vanishingDiagonal_mono
-- name    : Auto.aux_vanishingDiagonal_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:29:55.315996+00:00
-- url     : https://prove2.me/theorems/93ceec15-03d8-5b7c-bd61-2f8419c4de04
-- title:
--   Auto: aux vanishing Diagonal mono
-- statement:
--   This auxiliary monotonicity lemma is used to align the output constants of
--   the diagonal-band and positive-term implications.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1027-L1035
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1027-L1035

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

theorem Auto.aux_vanishingDiagonal_mono {n k : ℕ} {C D : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hC : 1 ≤ C) (hD : 1 ≤ D) (hCD : C ≤ D) :
    VanishingDiagonal n k C hk hkn hC →
      VanishingDiagonal n k D hk hkn hD := by sorry
