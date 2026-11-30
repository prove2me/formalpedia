-- Prove2me | Theorems.hex_d4.hex_c7.Thm_NullConeGravity_strict_clock_admission_from_fidelity
-- name    : NullConeGravity.strict_clock_admission_from_fidelity
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T00:50:09.763434+00:00
-- url     : https://prove2.me/theorems/d4c7b087-4e0b-5882-adf3-593d6a37fe16
-- title:
--   Strict clock admission from a single fidelity and cost witness
-- statement:
--   For a unit seed and a unit test vector in a complex inner product space, suppose the test vector's squared norm outside the chosen closed subspace is at most e. If its squared overlap a with the seed exceeds e, the seed's admitted probability is at least the square of the difference between sqrt(a (1-e)) and sqrt(e (1-a)), which is strictly positive.
-- source:
--   https://arxiv.org/html/2611.34924v1#S4.E27

import Mathlib

open scoped InnerProductSpace

theorem NullConeGravity.strict_clock_admission_from_fidelity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (window : Submodule ℂ H) [window.HasOrthogonalProjection]
    (seed witness : H) (unitSeed : ‖seed‖ = 1) (unitWitness : ‖witness‖ = 1)
    (energy : ℝ)
    (leakage : ‖windowᗮ.starProjection witness‖ ^ 2 ≤ energy)
    (strict : energy < ‖inner ℂ witness seed‖ ^ 2) :
    let overlap := ‖inner ℂ witness seed‖ ^ 2
    let margin := Real.sqrt (overlap * (1 - energy)) - Real.sqrt (energy * (1 - overlap))
    0 < margin ∧ margin ^ 2 ≤ ‖window.starProjection seed‖ ^ 2 := by
  sorry
