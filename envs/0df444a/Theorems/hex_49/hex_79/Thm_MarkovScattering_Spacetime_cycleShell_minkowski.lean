-- Prove2me | Theorems.hex_49.hex_79.Thm_MarkovScattering_Spacetime_cycleShell_minkowski
-- name    : MarkovScattering.Spacetime.cycleShell_minkowski
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:21:27.99358+00:00
-- url     : https://prove2.me/theorems/4979aee9-94bb-5e12-93eb-1ab19359065c
-- title:
--   Minkowski square of the observed shell of a biased cycle
-- statement:
--   On a cycle of length at least three, give the two directions weights exp(η) and exp(−η). Let energy be their sum and momentum be energy times the normalized signed drift. The measured energy is positive and the Minkowski square is four for every tilt and starting point.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L177-L184

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleShell_minkowski (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    0 < (cycleShell n η x).1 ∧ cycleMinkowskiSquare (cycleShell n η x) = 4 := by sorry
