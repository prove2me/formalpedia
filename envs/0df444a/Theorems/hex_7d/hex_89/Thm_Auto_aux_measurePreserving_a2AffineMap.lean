-- Prove2me | Theorems.hex_7d.hex_89.Thm_Auto_aux_measurePreserving_a2AffineMap
-- name    : Auto.aux_measurePreserving_a2AffineMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:51.750377+00:00
-- url     : https://prove2.me/theorems/7d896c60-df52-4075-a432-fdb35e657369
-- title:
--   Auto: aux measure Preserving a2 Affine Map
-- statement:
--   Auxiliary Haar change of variables `(t,x) ↦ (x,x₀-t)` used in the
--   single-cancellative A² calculation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1297-L1310
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1297-L1310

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

theorem Auto.aux_measurePreserving_a2AffineMap (d : ℕ) :
    MeasurePreserving
      (fun p : ℝ × RealVector (d + 1) => (p.2, p.2 0 - p.1)) volume volume := by sorry
