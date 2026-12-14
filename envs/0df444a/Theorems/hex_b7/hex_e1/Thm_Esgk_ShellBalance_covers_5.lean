-- Prove2me | Theorems.hex_b7.hex_e1.Thm_Esgk_ShellBalance_covers_5
-- name    : Esgk.ShellBalance.covers_5
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:49:40.255318+00:00
-- url     : https://prove2.me/theorems/b7e15148-791e-5e14-99f9-7c5ea76be9e0
-- title:
--   Weighted shells in radial cell 6 of 9
-- statement:
--   For centers with normalized radius between $(26)/30$ and $(27)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 6 of 9. Lean declaration Esgk.ShellBalance.covers_5.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_5 : Covers shellWeights 5 0 180 := by sorry
