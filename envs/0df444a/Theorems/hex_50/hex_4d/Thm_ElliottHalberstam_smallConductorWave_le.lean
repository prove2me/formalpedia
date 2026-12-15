-- Prove2me | Theorems.hex_50.hex_4d.Thm_ElliottHalberstam_smallConductorWave_le
-- name    : ElliottHalberstam.smallConductorWave_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:30.798987+00:00
-- url     : https://prove2.me/theorems/504dacc0-8c42-51f2-a59f-561bed75df30
-- title:
--   Each inducing primitive character occurs at most once at modulus q
-- statement:
--   Each inducing primitive character occurs at most once at modulus q.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L48-L69

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.smallConductorWave_le (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    ‖smallConductorWave x D a‖ / (q.totient : ℝ) ≤ smallConductorMass x D q := by sorry
