-- Prove2me | Theorems.hex_a3.hex_b5.Thm_MarkovScattering_Spacetime_cycleDrift_eq_tanh
-- name    : MarkovScattering.Spacetime.cycleDrift_eq_tanh
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:11:16.389476+00:00
-- url     : https://prove2.me/theorems/a3b5e67f-3025-54e7-8680-4389736ae0a4
-- title:
--   A biased cycle reads the hyperbolic tangent of the edge tilt
-- statement:
--   For a cycle with at least three sites, the clockwise transition probability minus the counterclockwise transition probability equals tanh(η) at every site, where η is the real edge tilt.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L193-L201

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleDrift_eq_tanh (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleDrift n η x = Real.tanh η := by sorry
