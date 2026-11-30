-- Prove2me | Theorems.hex_6e.hex_18.Thm_Auto_aux_measurePreserving_scalarAffine
-- name    : Auto.aux_measurePreserving_scalarAffine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:21:35.183944+00:00
-- url     : https://prove2.me/theorems/6e187703-77d4-581c-8bb0-5983a88f5d41
-- title:
--   Auto: aux measure Preserving scalar Affine
-- statement:
--   Auxiliary scalar affine map over a real-vector base.  This is the fibrewise
--   reflection-and-translation calculation used to prove Haar preservation of the
--   prism tail maps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1244-L1291
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1244-L1291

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

theorem Auto.aux_measurePreserving_scalarAffine (d : ℕ) (c : RealVector d → ℝ)
    (hc : Continuous c) :
    MeasurePreserving (fun p : ℝ × RealVector d => (c p.2 - p.1, p.2))
      volume volume := by sorry
