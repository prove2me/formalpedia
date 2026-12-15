-- Prove2me | Theorems.hex_99.hex_aa.Thm_ElliottHalberstam_exceptionalFourth_baseline
-- name    : ElliottHalberstam.exceptionalFourth_baseline
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:50.747853+00:00
-- url     : https://prove2.me/theorems/99aa7bb4-1547-5eae-bcf1-9a4c9c0b629d
-- title:
--   An explicit baseline for the exceptional fourth moment
-- statement:
--   An explicit baseline for the exceptional fourth moment. It uses no distribution hypothesis. Its exponent falls short for θ ≥ 1/2 when σ < 1/2.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L41-L81

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.exceptionalFourth_baseline {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalFourth σ θ A x ≤ 55296 * (Real.log x ^ 5 * (x : ℝ) ^ (4 - 3 * σ)) := by sorry
