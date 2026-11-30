-- Prove2me | Theorems.hex_67.hex_b2.Thm_MarkovScattering_Spacetime_axialDoppler_pos
-- name    : MarkovScattering.Spacetime.axialDoppler_pos
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:38:31.234126+00:00
-- url     : https://prove2.me/theorems/67b2a00c-d8bf-46ad-9f1a-a5cc656d1ae7
-- title:
--   Positive axial streaming denominator
-- statement:
--   If E>|q| and c∈[−1,1], then E−qc>0.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L37-L45

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.axialDoppler_pos {E q c : ℝ} (hE : |q| < E)
    (hc : c ∈ Icc (-1 : ℝ) 1) : 0 < E - q * c := by sorry
