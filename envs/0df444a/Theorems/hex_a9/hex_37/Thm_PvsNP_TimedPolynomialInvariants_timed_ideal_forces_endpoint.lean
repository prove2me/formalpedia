-- Prove2me | Theorems.hex_a9.hex_37.Thm_PvsNP_TimedPolynomialInvariants_timed_ideal_forces_endpoint
-- name    : PvsNP.TimedPolynomialInvariants.timed_ideal_forces_endpoint
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:47:05.322632+00:00
-- url     : https://prove2.me/theorems/a9371281-6f4e-555f-8d39-bcca954cb508
-- title:
--   Timed vanishing generators and their multipliers certify a terminal observation
-- statement:
--   Let a deterministic update act on arbitrary states. Fix an initial state, a finite horizon, finitely many timed generator equations with values in a ring, and a claimed value of a terminal observation. At time zero all generators vanish at the initial state. At each step before the horizon, the next generator evaluated after applying the update equals a sum of multiples of the current generators, for every state. At the terminal time, the observation minus its claimed value is a sum of multiples of the terminal generators for every state. Prove that the observation on the actual terminal state equals its claimed value.
-- source:
--   Finite-horizon algebraic inductive invariance, following the identity-based consecution method of Sankaranarayanan, Sipma and Manna, https://theory.stanford.edu/~sipma/papers/popl04.pdf.

import Mathlib

set_option autoImplicit false

theorem PvsNP.TimedPolynomialInvariants.timed_ideal_forces_endpoint {State K R : Type} [Fintype K] [Ring R]
    (step : State → State) (seed : State) (horizon : ℕ)
    (generator : ℕ → K → State → R) (multiplier : ℕ → K → K → State → R)
    (finalMultiplier : K → State → R) (observe : State → R) (claim : R)
    (initial : ∀ k, generator 0 k seed = 0)
    (preserves : ∀ t < horizon, ∀ k z,
      generator (t+1) k (step z) = ∑ j : K, multiplier t k j z * generator t j z)
    (terminal : ∀ z, observe z - claim = ∑ j : K, finalMultiplier j z * generator horizon j z) :
    observe ((step^[horizon]) seed) = claim := by sorry
