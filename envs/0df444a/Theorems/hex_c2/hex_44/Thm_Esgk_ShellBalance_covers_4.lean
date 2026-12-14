-- Prove2me | Theorems.hex_c2.hex_44.Thm_Esgk_ShellBalance_covers_4
-- name    : Esgk.ShellBalance.covers_4
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-12-14T06:47:29.214946+00:00
-- url     : https://prove2.me/theorems/c2449531-432c-50f2-a30c-2f79b4f73aff
-- title:
--   Weighted shells in radial cell 5 of 9
-- statement:
--   For centers with normalized radius between $(25)/30$ and $(26)/30$, the given shell weights admit a valid certificate row for every one of the 180 distance bins. Each row covers every allowable placement of up to three neighbors in signed radial cells.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Center cell 5 of 9. Lean declaration Esgk.ShellBalance.covers_4.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Definitions.hex_3a.hex_e0.Def_Esgk_ShellWeights

open Esgk.ShellBalance

theorem Esgk.ShellBalance.covers_4 : Covers shellWeights 4 0 180 := by sorry
