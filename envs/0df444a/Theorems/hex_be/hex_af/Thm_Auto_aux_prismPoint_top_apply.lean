-- Prove2me | Theorems.hex_be.hex_af.Thm_Auto_aux_prismPoint_top_apply
-- name    : Auto.aux_prismPoint_top_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:27.04217+00:00
-- url     : https://prove2.me/theorems/beaf9373-1ab7-59c9-b693-d9316a8b0b5f
-- title:
--   Auto: aux prism Point top apply
-- statement:
--   Auxiliary version of the top-point fact for an arbitrary singleton-fibre vector.
--   It is used to simplify the literal prism form before applying one-dimensional
--   cancellation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2164-L2168
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2164-L2168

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

theorem Auto.aux_prismPoint_top_apply (n : ℕ) (hn : 1 ≤ n) (y : RealVector n × RealVector n)
    (x : RealVector (n - n + 1)) (h : Fin n → Fin 2) (i : Fin (n - n + 1)) :
    prismPoint (n := n) (k := n) hn le_rfl y x h i = cubeCorner y h := by sorry
