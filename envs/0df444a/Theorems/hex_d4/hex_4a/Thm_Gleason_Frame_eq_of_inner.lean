-- Prove2me | Theorems.hex_d4.hex_4a.Thm_Gleason_Frame_eq_of_inner
-- name    : Gleason.Frame.eq_of_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T18:58:21.819934+00:00
-- url     : https://prove2.me/theorems/d44a228b-4632-4c4a-b0c4-0ef9b91162b4
-- title:
--   Frame: eq of inner
-- statement:
--   Two vectors with the same frame coordinates are equal.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L141-L145
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L141-L145

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F

theorem Gleason.Frame.eq_of_inner {a b : EuclideanSpace ℝ (Fin 3)} (h1 : ⟪p, a⟫_ℝ = ⟪p, b⟫_ℝ)
    (h2 : ⟪q, a⟫_ℝ = ⟪q, b⟫_ℝ) (h3 : ⟪r, a⟫_ℝ = ⟪r, b⟫_ℝ) : a = b := by sorry
