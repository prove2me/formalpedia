-- Prove2me | Theorems.hex_90.hex_db.Thm_ElliottHalberstam_level05001_of_level05005
-- name    : ElliottHalberstam.level05001_of_level05005
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:14.330672+00:00
-- url     : https://prove2.me/theorems/90dbbdd6-4c49-5704-b84c-f8d7dc82d16d
-- title:
--   EH at level 0.5005 implies EH at level 0.5001
-- statement:
--   If `EHLevel (1001/2000)` holds then so does `EHLevel (5001/10000)` (monotonicity in the level).
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L113-L114

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.level05001_of_level05005 (h : EHLevel (1001 / 2000)) : EHLevel (5001 / 10000) := by sorry
