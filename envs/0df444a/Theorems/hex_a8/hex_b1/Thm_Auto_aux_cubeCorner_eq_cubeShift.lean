-- Prove2me | Theorems.hex_a8.hex_b1.Thm_Auto_aux_cubeCorner_eq_cubeShift
-- name    : Auto.aux_cubeCorner_eq_cubeShift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:29.484868+00:00
-- url     : https://prove2.me/theorems/a8b1a47b-fad6-42ce-bbc6-e5f8b5e85cfe
-- title:
--   Auto: aux cube Corner eq cube Shift
-- statement:
--   The first block of a prism pullback is the corresponding cube translation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1588-L1593
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1588-L1593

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

theorem Auto.aux_cubeCorner_eq_cubeShift (k : ℕ) (h : Fin k → Fin 2)
    (a u : RealVector k) :
    cubeCorner (a, a + u) h = cubeShift k k le_rfl h u a := by sorry
