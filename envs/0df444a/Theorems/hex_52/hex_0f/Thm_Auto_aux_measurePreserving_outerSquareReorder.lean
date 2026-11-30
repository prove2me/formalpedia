-- Prove2me | Theorems.hex_52.hex_0f.Thm_Auto_aux_measurePreserving_outerSquareReorder
-- name    : Auto.aux_measurePreserving_outerSquareReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:22.216671+00:00
-- url     : https://prove2.me/theorems/520f8644-825f-415d-9dc1-49bfaa12e524
-- title:
--   Auto: aux measure Preserving outer Square Reorder
-- statement:
--   Auxiliary Haar preservation of `aux_outerSquareReorder`, used only by
--   `aux_measurePreserving_singlyCancellativeA2SourceSquareReorder`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5759-L5793
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5759-L5793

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

theorem Auto.aux_measurePreserving_outerSquareReorder
    (Y R X T : Type*) [MeasureSpace Y] [MeasureSpace R]
    [MeasureSpace X] [MeasureSpace T]
    [SFinite (volume : Measure Y)] [SFinite (volume : Measure R)]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure T)] :
    MeasurePreserving (aux_outerSquareReorder Y R X T) volume volume := by sorry
