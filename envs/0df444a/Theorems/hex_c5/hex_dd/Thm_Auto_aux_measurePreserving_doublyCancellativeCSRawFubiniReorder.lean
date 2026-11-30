-- Prove2me | Theorems.hex_c5.hex_dd.Thm_Auto_aux_measurePreserving_doublyCancellativeCSRawFubiniReorder
-- name    : Auto.aux_measurePreserving_doublyCancellativeCSRawFubiniReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:04.21995+00:00
-- url     : https://prove2.me/theorems/c5dd2337-d9b6-51ce-960d-dd15368cece9
-- title:
--   Auto: aux measure Preserving doubly Cancellative CSRaw Fubini Reorder
-- statement:
--   Haar preservation of the raw doubly-cancellative Fubini reassociation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8345-L8397
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8345-L8397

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

theorem Auto.aux_measurePreserving_doublyCancellativeCSRawFubiniReorder (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSRawFubiniReorder k) volume volume := by sorry
