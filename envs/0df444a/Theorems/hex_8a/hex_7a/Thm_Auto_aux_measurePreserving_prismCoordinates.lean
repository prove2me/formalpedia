-- Prove2me | Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates
-- name    : Auto.aux_measurePreserving_prismCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:08:26.488361+00:00
-- url     : https://prove2.me/theorems/8a7ae012-7c0f-5035-b95d-bc37fe50b25d
-- title:
--   Auto: aux measure Preserving prism Coordinates
-- statement:
--   The global prism coordinate substitution preserves Haar volume.  This packages
--   the change from $(y^1,x_{k-1})$ to `(u,s)` and the remaining-coordinate
--   relabelling, so it can be used as a single change of variables in the prism
--   Brascamp--Lieb estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1795-L1890
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1795-L1890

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

theorem Auto.aux_measurePreserving_prismCoordinates (n k : ℕ) (hkn : k ≤ n) :
    MeasurePreserving (aux_prismCoordinates n k hkn) volume volume := by sorry
