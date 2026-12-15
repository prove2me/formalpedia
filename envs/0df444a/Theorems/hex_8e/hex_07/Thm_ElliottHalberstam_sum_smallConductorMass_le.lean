-- Prove2me | Theorems.hex_8e.hex_07.Thm_ElliottHalberstam_sum_smallConductorMass_le
-- name    : ElliottHalberstam.sum_smallConductorMass_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:31.023758+00:00
-- url     : https://prove2.me/theorems/8e07584a-69a8-51bf-a2e7-25ce8e7f5df0
-- title:
--   A finite estimate for arbitrary Q and D, including D = 0 and D > Q
-- statement:
--   A finite estimate for arbitrary Q and D, including D = 0 and D > Q.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L93-L116

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_smallConductorMass_le (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, smallConductorMass x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) * ∑ d ∈ Icc 2 D, (d : ℝ) * EPsi x d := by sorry
