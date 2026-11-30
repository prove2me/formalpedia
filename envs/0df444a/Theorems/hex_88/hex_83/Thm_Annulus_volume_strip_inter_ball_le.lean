-- Prove2me | Theorems.hex_88.hex_83.Thm_Annulus_volume_strip_inter_ball_le
-- name    : Annulus.volume_strip_inter_ball_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:35.054268+00:00
-- url     : https://prove2.me/theorems/88831b69-a486-5f54-87df-784bc5c34b4e
-- title:
--   Annulus: volume strip inter ball le
-- statement:
--   A strip of half-width `t` around the line `⟪x,n⟫ = m`, intersected with a disk of
--   radius `R`, has area at most `4Rt`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L187-L223
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L187-L223

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.volume_strip_inter_ball_le {n : Plane} (hn : ‖n‖ = 1) (m t : ℝ) (c : Plane) (R : ℝ) :
    volume ({x : Plane | |inner ℝ x n - m| ≤ t} ∩ closedBall c R) ≤
      ENNReal.ofReal (4 * R * t) := by sorry
