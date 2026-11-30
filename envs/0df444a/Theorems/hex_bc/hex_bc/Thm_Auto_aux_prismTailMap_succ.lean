-- Prove2me | Theorems.hex_bc.hex_bc.Thm_Auto_aux_prismTailMap_succ
-- name    : Auto.aux_prismTailMap_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:25.274223+00:00
-- url     : https://prove2.me/theorems/bcbcbba9-ad9a-48c3-9c93-7f3352bc37b5
-- title:
--   Auto: aux prism Tail Map succ
-- statement:
--   Deleting a non-first distinguished coordinate inserts the affine scalar in the
--   first remaining tail coordinate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1533-L1541
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1533-L1541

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

theorem Auto.aux_prismTailMap_succ {k d : ℕ} (j : Fin (d + 1)) (s : ℝ)
    (a : RealVector k) (t : RealVector (d + 1)) :
    aux_prismTailMap (Fin.succ j) s a t =
      Fin.cons (s - coordinateSum a - coordinateSum t) (eraseVector j t) := by sorry
