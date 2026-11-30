-- Prove2me | Theorems.hex_cb.hex_4f.Thm_MarkovScattering_Spacetime_velocityJump_iff_future_shell
-- name    : MarkovScattering.Spacetime.velocityJump_iff_future_shell
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:42:23.807648+00:00
-- url     : https://prove2.me/theorems/cb4fd0e5-129d-5558-99b7-f71cb47a4f08
-- title:
--   The uniform axial two-phase observer reads the future mass shell in 3+1 dimensions
-- statement:
--   Fix γ>0 and let p=(E,pₓ,pᵧ,p_z). The observer selects the axial chart with tilt magnitude √(pₓ²+pᵧ²+p_z²), redraws the axial cosine uniformly on [−1,1], and retains two dwell phases with the same rate γ. Its tilted generator has eigenvalue E−γ with both phase functions positive on the physical cosines if and only if E>0 and E²−pₓ²−pᵧ²−p_z²=γ².
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeLorentz.lean#L38-L44

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.velocityJump_iff_future_shell {γ : ℝ} (hγ : 0 < γ) (p : EnergyMomentum) :
    HasAxialVelocityJumpEigenpair γ p ↔ 0 < p.energy ∧ p.square = γ ^ 2 := by sorry
