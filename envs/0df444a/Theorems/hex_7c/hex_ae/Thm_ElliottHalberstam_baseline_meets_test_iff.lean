-- Prove2me | Theorems.hex_7c.hex_ae.Thm_ElliottHalberstam_baseline_meets_test_iff
-- name    : ElliottHalberstam.baseline_meets_test_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:55.925932+00:00
-- url     : https://prove2.me/theorems/7cae59ac-292e-5e3b-8a0a-2e9e1898cbc1
-- title:
--   When the fourth-moment baseline meets the power test
-- statement:
--   `4 − 3σ < 4 − 3θ` holds if and only if `θ < σ`: the explicit baseline for the exceptional fourth moment meets the strict power test only when `θ < σ`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L83-L85

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.baseline_meets_test_iff (σ θ : ℝ) :
    4 - 3 * σ < 4 - 3 * θ ↔ θ < σ := by sorry
