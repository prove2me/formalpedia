-- Prove2me | Theorems.hex_a1.hex_91.Thm_MarkovScattering_Spacetime_axialPositiveEigenpair_above_streaming
-- name    : MarkovScattering.Spacetime.axialPositiveEigenpair_above_streaming
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:38:30.195078+00:00
-- url     : https://prove2.me/theorems/a191b7e6-fa2e-5475-8bd7-0b8684780078
-- title:
--   Positivity of the phase functions forces energy above axial streaming
-- statement:
--   For γ>0, a two-phase eigenpair whose two phase functions are positive on [−1,1] has shifted energy E>|q|.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L158-L169

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.axialPositiveEigenpair_above_streaming {γ q E : ℝ} {f : AxialObservable}
    (hγ : 0 < γ) (hf : IsPositiveAxialEigenpair γ q E f) : |q| < E := by sorry
