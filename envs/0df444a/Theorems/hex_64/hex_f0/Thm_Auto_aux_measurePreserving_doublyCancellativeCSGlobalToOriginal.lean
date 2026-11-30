-- Prove2me | Theorems.hex_64.hex_f0.Thm_Auto_aux_measurePreserving_doublyCancellativeCSGlobalToOriginal
-- name    : Auto.aux_measurePreserving_doublyCancellativeCSGlobalToOriginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:35.45558+00:00
-- url     : https://prove2.me/theorems/64f0a05e-cf32-578c-b1b6-ec181f3bfa96
-- title:
--   Auto: aux measure Preserving doubly Cancellative CSGlobal To Original
-- statement:
--   Haar preservation of the doubled global-to-original prism-coordinate
--   transport.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7206-L7223
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7206-L7223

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

theorem Auto.aux_measurePreserving_doublyCancellativeCSGlobalToOriginal
    (n k : ℕ) (hkn : k ≤ n) :
    MeasurePreserving (aux_doublyCancellativeCSGlobalToOriginal n k hkn)
      volume volume := by sorry
