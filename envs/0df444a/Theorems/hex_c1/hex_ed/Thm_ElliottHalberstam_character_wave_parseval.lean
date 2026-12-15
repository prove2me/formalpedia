-- Prove2me | Theorems.hex_c1.hex_ed.Thm_ElliottHalberstam_character_wave_parseval
-- name    : ElliottHalberstam.character_wave_parseval
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:23.712773+00:00
-- url     : https://prove2.me/theorems/c1ed400d-e213-51d2-9ca3-39993ed0f837
-- title:
--   Parseval for an arbitrary subset of characters, including the empty set
-- statement:
--   Parseval for an arbitrary subset of characters, including the empty set.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ResidueMeanSquare.lean#L33-L56

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.character_wave_parseval {q : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖∑ χ ∈ S, (starRingEnd ℂ) (χ a) * c χ‖ ^ 2 =
      q.totient * ∑ χ ∈ S, ‖c χ‖ ^ 2 := by sorry
