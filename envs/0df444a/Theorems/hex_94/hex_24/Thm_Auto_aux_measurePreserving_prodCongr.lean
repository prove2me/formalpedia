-- Prove2me | Theorems.hex_94.hex_24.Thm_Auto_aux_measurePreserving_prodCongr
-- name    : Auto.aux_measurePreserving_prodCongr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:32.201918+00:00
-- url     : https://prove2.me/theorems/9424ebee-a60c-5fea-b64b-63770f476799
-- title:
--   Auto: aux measure Preserving prod Congr
-- statement:
--   Auxiliary product transport for the coordinate permutation in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used only by
--   `aux_measurePreserving_singlyCancellativeA2SourceSquareReorder`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5658-L5668
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5658-L5668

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

theorem Auto.aux_measurePreserving_prodCongr
    {A B C D : Type*} [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [SFinite (volume : Measure C)] [SFinite (volume : Measure D)]
    (e₁ : A ≃ᵐ B) (e₂ : C ≃ᵐ D)
    (h₁ : MeasurePreserving e₁ volume volume)
    (h₂ : MeasurePreserving e₂ volume volume) :
    MeasurePreserving (MeasurableEquiv.prodCongr e₁ e₂) volume volume := by sorry
