-- Prove2me | Theorems.hex_a5.hex_ed.Thm_ElliottHalberstam_primitiveBound_iff_largeConductorBound
-- name    : ElliottHalberstam.primitiveBound_iff_largeConductorBound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:42.808601+00:00
-- url     : https://prove2.me/theorems/a5ed36de-75cf-5d86-8750-8b2832f633ed
-- title:
--   Primitive bound is equivalent to the large-conductor bound
-- statement:
--   For `θ < 1`, `A > 0`, `B ≥ 0`: the level-`θ` bound for `EPrimitive` saving `(log x)^A` holds if and only if `LargeConductorBound θ A B`, where characters of conductor at most `(log x)^B` are dropped. The transfer preserves `θ` and `A`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L168-L194

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveBound_iff_largeConductorBound {θ A B : ℝ}
    (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    (∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q ≤ C * x / Real.log x ^ A) ↔
      LargeConductorBound θ A B := by sorry
