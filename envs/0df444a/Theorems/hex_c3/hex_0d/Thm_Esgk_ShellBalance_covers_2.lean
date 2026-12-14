-- Prove2me | Theorems.hex_c3.hex_0d.Thm_Esgk_ShellBalance_covers_2
-- name    : Esgk.ShellBalance.covers_2
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:47:22.747391+00:00
-- url     : https://prove2.me/theorems/c30d1c67-2a66-5bcc-922f-f4391221d049
-- title:
--   Weighted shells in radial cell 3 of 9
-- statement:
--   For centers with normalized radius between $(23)/30$ and $(24)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 3 of 9. Lean declaration Esgk.ShellBalance.covers_2.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_2 : Covers shellWeights 2 0 180 := by sorry
