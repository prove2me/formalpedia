-- Prove2me | Theorems.hex_b1.hex_97.Thm_Auto_aux_prod_cubeCorners_snoc
-- name    : Auto.aux_prod_cubeCorners_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:04:23.932951+00:00
-- url     : https://prove2.me/theorems/b197ad94-cbe0-50b3-8cf1-39e424f21a9d
-- title:
--   Auto: aux prod cube Corners snoc
-- statement:
--   Auxiliary finite-index reindexing of cube corners by their final binary
--   coordinate.  It is used to separate the two copies of the new cube coordinate
--   in the A² calculation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L848-L865
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L848-L865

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

theorem Auto.aux_prod_cubeCorners_snoc {M : Type*} [CommMonoid M] (k : ℕ)
    (f : (Fin (k + 1) → Fin 2) → M) :
    (∏ h : Fin (k + 1) → Fin 2, f h) =
      ∏ h : Fin k → Fin 2, ∏ a : Fin 2, f (Fin.snoc h a) := by sorry
