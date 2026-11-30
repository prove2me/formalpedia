-- Prove2me | Theorems.hex_6b.hex_81.Thm_Auto_aux_doublyCancellativeCSRawFubiniReorder_apply
-- name    : Auto.aux_doublyCancellativeCSRawFubiniReorder_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:30.812131+00:00
-- url     : https://prove2.me/theorems/6b815fd1-aaf2-4988-89c0-f039613e2ecc
-- title:
--   Auto: aux doubly Cancellative CSRaw Fubini Reorder apply
-- statement:
--   Coordinate formula for `aux_doublyCancellativeCSRawFubiniReorder`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8338-L8342
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8338-L8342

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

theorem Auto.aux_doublyCancellativeCSRawFubiniReorder_apply (k : ℕ)
    (y : RealVector (k + 1) × RealVector (k + 1)) (t r q : ℝ)
    (x : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeCSRawFubiniReorder k ((y, (t, (r, x))), q) =
      (((y, (t, x)), q), r) := by sorry
