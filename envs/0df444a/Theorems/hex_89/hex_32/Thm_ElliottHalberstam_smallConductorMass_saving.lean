-- Prove2me | Theorems.hex_89.hex_32.Thm_ElliottHalberstam_smallConductorMass_saving
-- name    : ElliottHalberstam.smallConductorMass_saving
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:41.032583+00:00
-- url     : https://prove2.me/theorems/89327bb5-c084-5fda-b209-85d8b9637917
-- title:
--   The dropped mass saves any fixed power of log x, uniformly in Q ≤ x and D ≤ (log x)^B
-- statement:
--   The dropped mass saves any fixed power of log x, uniformly in Q ≤ x and D ≤ (log x)^B. The Siegel–Walfisz exponent pays for D² and the sum of reciprocal totients.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L118-L149

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.smallConductorMass_saving {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, smallConductorMass x D q ≤ K * x / Real.log x ^ A := by sorry
