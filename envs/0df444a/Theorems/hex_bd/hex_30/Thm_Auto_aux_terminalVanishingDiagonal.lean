-- Prove2me | Theorems.hex_bd.hex_30.Thm_Auto_aux_terminalVanishingDiagonal
-- name    : Auto.aux_terminalVanishingDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:24.422668+00:00
-- url     : https://prove2.me/theorems/bd30301d-cb34-532c-b673-11833b1f4f8b
-- title:
--   Auto: aux terminal Vanishing Diagonal
-- statement:
--   The Auto construction uses the aux terminal Vanishing Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L847-L851
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L847-L851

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

theorem Auto.aux_terminalVanishingDiagonal {n : ℕ} (hn : 1 ≤ n) :
    VanishingDiagonal n n 1 hn le_rfl (by norm_num) := by sorry
