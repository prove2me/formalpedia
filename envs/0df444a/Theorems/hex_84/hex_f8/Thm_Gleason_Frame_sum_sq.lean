-- Prove2me | Theorems.hex_84.hex_f8.Thm_Gleason_Frame_sum_sq
-- name    : Gleason.Frame.sum_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:06.612581+00:00
-- url     : https://prove2.me/theorems/84f87257-2b90-4db0-ac32-934122a984fe
-- title:
--   Frame: sum sq
-- statement:
--   Parseval: `⟪p,s⟫² + ⟪q,s⟫² + ⟪r,s⟫² = ‖s‖²`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L148-L155
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L148-L155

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

theorem Gleason.Frame.sum_sq (s : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, s⟫_ℝ ^ 2 + ⟪q, s⟫_ℝ ^ 2 + ⟪r, s⟫_ℝ ^ 2 = ‖s‖ ^ 2 := by sorry
