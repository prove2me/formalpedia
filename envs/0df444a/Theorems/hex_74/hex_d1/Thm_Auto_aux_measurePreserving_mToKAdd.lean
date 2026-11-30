-- Prove2me | Theorems.hex_74.hex_d1.Thm_Auto_aux_measurePreserving_mToKAdd
-- name    : Auto.aux_measurePreserving_mToKAdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:32.288568+00:00
-- url     : https://prove2.me/theorems/74d196e4-92e7-5ef6-8cf6-9c5ff4cce132
-- title:
--   Auto: aux measure Preserving m To KAdd
-- statement:
--   Haar preservation of the final addition step.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L174-L182
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L174-L182

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_mToKAdd (d : ℕ) :
    MeasurePreserving (aux_mToKAdd d) volume volume := by sorry
