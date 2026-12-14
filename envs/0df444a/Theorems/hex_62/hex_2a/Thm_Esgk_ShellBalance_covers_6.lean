-- Prove2me | Theorems.hex_62.hex_2a.Thm_Esgk_ShellBalance_covers_6
-- name    : Esgk.ShellBalance.covers_6
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:49:41.33032+00:00
-- url     : https://prove2.me/theorems/622a4431-61ab-59c9-8dd3-3c7c01fea06f
-- title:
--   Weighted shells in radial cell 7 of 9
-- statement:
--   For centers with normalized radius between $(27)/30$ and $(28)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 7 of 9. Lean declaration Esgk.ShellBalance.covers_6.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_6 : Covers shellWeights 6 0 180 := by sorry
