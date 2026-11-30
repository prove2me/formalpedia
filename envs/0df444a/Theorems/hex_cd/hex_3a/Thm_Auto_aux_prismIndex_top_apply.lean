-- Prove2me | Theorems.hex_cd.hex_3a.Thm_Auto_aux_prismIndex_top_apply
-- name    : Auto.aux_prismIndex_top_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:32.561656+00:00
-- url     : https://prove2.me/theorems/cd3af3c3-5668-412a-a644-f8bccae28397
-- title:
--   Auto: aux prism Index top apply
-- statement:
--   Auxiliary version of the top-index fact for an arbitrary element of the singleton fibre.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2153-L2157
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2153-L2157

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

theorem Auto.aux_prismIndex_top_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - n + 1)) :
    prismIndex (n := n) (k := n) hn le_rfl i = aux_topIndex n hn := by sorry
