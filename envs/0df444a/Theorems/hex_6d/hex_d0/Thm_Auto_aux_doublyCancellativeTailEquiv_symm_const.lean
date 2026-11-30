-- Prove2me | Theorems.hex_6d.hex_d0.Thm_Auto_aux_doublyCancellativeTailEquiv_symm_const
-- name    : Auto.aux_doublyCancellativeTailEquiv_symm_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:50.366978+00:00
-- url     : https://prove2.me/theorems/6dd0310d-4d1f-5dc5-a96e-5ef4b608eea8
-- title:
--   Auto: aux doubly Cancellative Tail Equiv symm const
-- statement:
--   Auxiliary constant-tail formula for the inverse reindexing in
--   `aux_doublyCancellativeCSPairingSwap`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7681-L7687
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7681-L7687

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

theorem Auto.aux_doublyCancellativeTailEquiv_symm_const (k : ℕ) (t : ℝ) :
    (aux_doublyCancellativeTailEquiv k).symm (fun _ : Fin 1 => t) =
      (fun _ : Fin (k + 1 + 1 - (k + 1)) => t) := by sorry
