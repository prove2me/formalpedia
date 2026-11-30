-- Prove2me | Theorems.hex_8f.hex_f6.Thm_Auto_aux_prod_cubeCorners_snoc_two
-- name    : Auto.aux_prod_cubeCorners_snoc_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:21:21.254038+00:00
-- url     : https://prove2.me/theorems/8ff626c6-39c1-5dc3-a954-2e6799878fdb
-- title:
--   Auto: aux prod cube Corners snoc two
-- statement:
--   Auxiliary two-valued form of `aux_prod_cubeCorners_snoc`, used to write the
--   two duplicated corner products in the singly-cancellative A² identity.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L871-L878
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L871-L878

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

theorem Auto.aux_prod_cubeCorners_snoc_two {M : Type*} [CommMonoid M] (k : ℕ)
    (f : (Fin (k + 1) → Fin 2) → M) :
    (∏ h : Fin (k + 1) → Fin 2, f h) =
      ∏ h : Fin k → Fin 2, f (Fin.snoc h 0) * f (Fin.snoc h 1) := by sorry
