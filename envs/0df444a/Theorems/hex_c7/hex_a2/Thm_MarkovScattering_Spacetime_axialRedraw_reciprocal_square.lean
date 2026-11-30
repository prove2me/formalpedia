-- Prove2me | Theorems.hex_c7.hex_a2.Thm_MarkovScattering_Spacetime_axialRedraw_reciprocal_square
-- name    : MarkovScattering.Spacetime.axialRedraw_reciprocal_square
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:39:19.373778+00:00
-- url     : https://prove2.me/theorems/c7a2542b-ba7d-5f12-9240-33648ae87d43
-- title:
--   Uniform axial redraw of the reciprocal square
-- statement:
--   Under the uniform axial cosine law on [−1,1], the expectation of 1/(E−qc)² is 1/(E²−q²) whenever E>|q|.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L47-L72

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.axialRedraw_reciprocal_square {E q : ℝ} (hE : |q| < E) :
    axialRedraw (fun c => 1 / (E - q * c) ^ 2) = 1 / (E ^ 2 - q ^ 2) := by sorry
