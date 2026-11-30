-- Prove2me | Theorems.hex_da.hex_7d.Thm_MarkovScattering_Spacetime_cycleShell_parametrizes
-- name    : MarkovScattering.Spacetime.cycleShell_parametrizes
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T06:06:17.132403+00:00
-- url     : https://prove2.me/theorems/da7d6127-cfd2-5adf-a283-5393fc9fe1b2
-- title:
--   The biased-cycle tilt parametrizes the entire positive-energy mass-two shell
-- statement:
--   Fix any site of a cycle with at least three sites. A real pair (E,p) is observed for exactly one real tilt if and only if E > 0 and E² − p² = 4, in this model’s normalization.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L223-L254

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

theorem MarkovScattering.Spacetime.cycleShell_parametrizes (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) (z : ℝ × ℝ) :
    (∃! η : ℝ, cycleShell n η x = z) ↔ 0 < z.1 ∧ cycleMinkowskiSquare z = 4 := by sorry
