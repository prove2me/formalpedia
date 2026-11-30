-- Prove2me | Theorems.hex_b8.hex_4d.Thm_Auto_aux_measurePreserving_prismTailMap
-- name    : Auto.aux_measurePreserving_prismTailMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:03.493324+00:00
-- url     : https://prove2.me/theorems/b84df543-5227-5473-99ea-5bcf852cd777
-- title:
--   Auto: aux measure Preserving prism Tail Map
-- statement:
--   Each prism tail-coordinate map is Haar preserving.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1544-L1585
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1544-L1585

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

theorem Auto.aux_measurePreserving_prismTailMap (k d : ℕ) (i : Fin (d + 1))
    (s : ℝ) (a : RealVector k) :
    MeasurePreserving (aux_prismTailMap i s a) volume volume := by sorry
