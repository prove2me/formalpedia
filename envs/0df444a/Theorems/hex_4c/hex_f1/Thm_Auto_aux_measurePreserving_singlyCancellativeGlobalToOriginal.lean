-- Prove2me | Theorems.hex_4c.hex_f1.Thm_Auto_aux_measurePreserving_singlyCancellativeGlobalToOriginal
-- name    : Auto.aux_measurePreserving_singlyCancellativeGlobalToOriginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:47.426608+00:00
-- url     : https://prove2.me/theorems/4cf17434-c250-5076-8106-77334dad885a
-- title:
--   Auto: aux measure Preserving singly Cancellative Global To Original
-- statement:
--   The global-to-original raw-coordinate transport preserves Haar volume.  It
--   combines the established prism-coordinate transformation with a Fubini block
--   reordering.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3524-L3537
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3524-L3537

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

theorem Auto.aux_measurePreserving_singlyCancellativeGlobalToOriginal (n k : ℕ)
    (hkn : k ≤ n) :
    MeasurePreserving (aux_singlyCancellativeGlobalToOriginal n k hkn) volume volume := by sorry
