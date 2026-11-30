-- Prove2me | Theorems.hex_70.hex_18.Thm_Auto_aux_prismTailSplitEquiv_apply
-- name    : Auto.aux_prismTailSplitEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:22.144487+00:00
-- url     : https://prove2.me/theorems/70185df1-b277-535b-a706-068c5e227710
-- title:
--   Auto: aux prism Tail Split Equiv apply
-- statement:
--   The tail-coordinate splitting has the expected deleted-coordinate formula.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1495-L1497
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1495-L1497

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_prismTailSplitEquiv_apply (d : ℕ) (j : Fin (d + 1))
    (t : RealVector (d + 1)) :
    aux_prismTailSplitEquiv d j t = (t j, eraseVector j t) := by sorry
