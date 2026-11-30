-- Prove2me | Theorems.hex_49.hex_cd.Thm_MarkovScattering_Spacetime_cycleShell_add_tilt
-- name    : MarkovScattering.Spacetime.cycleShell_add_tilt
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:11:16.414458+00:00
-- url     : https://prove2.me/theorems/49cdde25-9810-5025-aeb4-dc9fc5c6d805
-- title:
--   Changing the walk’s edge tilt boosts its observed energy and momentum
-- statement:
--   In the biased nearest-neighbor model on a cycle with at least three sites, increasing the tilt η by any real s sends the energy and momentum observed at the same site to their Lorentz boost of parameter s.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L187-L191

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleShell_add_tilt (n : ℕ) (hn : 3 ≤ n) (η s : ℝ) (x : ZMod n) :
    cycleShell n (η + s) x = cycleBoost s (cycleShell n η x) := by sorry
