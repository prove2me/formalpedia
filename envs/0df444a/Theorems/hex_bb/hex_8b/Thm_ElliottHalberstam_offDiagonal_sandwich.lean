-- Prove2me | Theorems.hex_bb.hex_8b.Thm_ElliottHalberstam_offDiagonal_sandwich
-- name    : ElliottHalberstam.offDiagonal_sandwich
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:20.659716+00:00
-- url     : https://prove2.me/theorems/bb8b71ec-fcc4-5ce5-aa18-61d0dec4b5ce
-- title:
--   The off-diagonal captures the large wave to within one diagonal root
-- statement:
--   The off-diagonal captures the large wave to within one diagonal root.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterOffDiagonal.lean#L51-L72

import Mathlib
import Definitions.hex_d4.hex_7c.Def_EH_CharacterOffDiagonal

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.offDiagonal_sandwich (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    EOff x D q ≤ ELarge x D q ∧ ELarge x D q ≤ EOff x D q + diagonalRoot x D q := by sorry
