-- Prove2me | Theorems.hex_c0.hex_46.Thm_ElliottHalberstam_trimmedError_saving
-- name    : ElliottHalberstam.trimmedError_saving
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:32.418031+00:00
-- url     : https://prove2.me/theorems/c0466c24-7a47-5fbd-ba40-59e64da6c87c
-- title:
--   Unconditional maximum after removing the stated exceptional fraction
-- statement:
--   Unconditional maximum after removing the stated exceptional fraction. The removed classes may depend on both x and q.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ResidueMeanSquare.lean#L211-L236

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.trimmedError_saving {θ A B : ℝ} (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, trimmedError x B q ≤ C * x / Real.log x ^ A := by sorry
