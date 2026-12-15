-- Prove2me | Theorems.hex_d6.hex_bb.Thm_ElliottHalberstam_level05001_iff_weight
-- name    : ElliottHalberstam.level05001_iff_weight
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:04.405431+00:00
-- url     : https://prove2.me/theorems/d6bb11e9-57fc-5542-9ff1-c06a593e8e34
-- title:
--   EH(0.5001) is equivalent to an exceptional-weight bound
-- statement:
--   `EHLevel (5001/10000)` holds if and only if `ExceptionalWeightBound referenceLevel (5001/10000)`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L97-L99

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.level05001_iff_weight :
    EHLevel (5001 / 10000) ↔ ExceptionalWeightBound referenceLevel (5001 / 10000) := by sorry
