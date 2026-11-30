-- Prove2me | Theorems.hex_51.hex_a8.Thm_MarkovScattering_Spacetime_cycleBoost_preserves_square
-- name    : MarkovScattering.Spacetime.cycleBoost_preserves_square
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:05:28.760843+00:00
-- url     : https://prove2.me/theorems/51a8ee00-ef0f-5faa-beb5-08c1994ac376
-- title:
--   The biased-cycle boost preserves the Minkowski square
-- statement:
--   For every real boost parameter s and pair of real numbers (E,p), the model’s hyperbolic boost preserves the quantity E² − p². This includes arbitrary input pairs, whether or not the particular walk realizes them.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L163-L169

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleBoost_preserves_square (s : ℝ) (z : ℝ × ℝ) :
    cycleMinkowskiSquare (cycleBoost s z) = cycleMinkowskiSquare z := by sorry
