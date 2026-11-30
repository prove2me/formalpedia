-- Prove2me | Theorems.hex_cc.hex_7c.Thm_Gleason_inner_cross_perm
-- name    : Gleason.inner_cross_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:52:14.998819+00:00
-- url     : https://prove2.me/theorems/cc7c62bf-72ee-4c52-8636-5cafd4191349
-- title:
--   Gleason: inner cross perm
-- statement:
--   The cyclic symmetry of the scalar triple product: `⟪u, v × w⟫ = ⟪w, u × v⟫`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L66-L69
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L66-L69

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.inner_cross_perm (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross v w⟫_ℝ = ⟪w, cross u v⟫_ℝ := by sorry
