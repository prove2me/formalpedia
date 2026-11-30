-- Prove2me | Theorems.hex_49.hex_c5.Thm_Auto_aux_prismTailMap_zero
-- name    : Auto.aux_prismTailMap_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:10:36.027846+00:00
-- url     : https://prove2.me/theorems/49c5817b-3441-5c86-afe1-67e7f57c0c85
-- title:
--   Auto: aux prism Tail Map zero
-- statement:
--   The prism tail map is the identity when the distinguished coordinate is first.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1523-L1527
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1523-L1527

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

theorem Auto.aux_prismTailMap_zero {k d : ℕ} (s : ℝ) (a : RealVector k)
    (t : RealVector d) :
    aux_prismTailMap (0 : Fin (d + 1)) s a t = t := by sorry
