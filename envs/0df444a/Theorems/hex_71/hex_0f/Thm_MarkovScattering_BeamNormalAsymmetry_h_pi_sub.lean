-- Prove2me | Theorems.hex_71.hex_0f.Thm_MarkovScattering_BeamNormalAsymmetry_h_pi_sub
-- name    : MarkovScattering.BeamNormalAsymmetry.h_pi_sub
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T05:59:00.99455+00:00
-- url     : https://prove2.me/theorems/710fd9bb-ccda-5110-a91e-675e4af773a7
-- title:
--   Reflection reverses the high-energy Møller spin-asymmetry coefficient
-- statement:
--   The angular function h in the quoted high-energy beam-normal asymmetry satisfies h(π − θ) = −h(θ) for every real θ, with the Lean real functions defined on their total domains. On physical angles this reverses the sign on exchanging the two outgoing electron directions.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L125-L134

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology

theorem MarkovScattering.BeamNormalAsymmetry.h_pi_sub (θ : ℝ) : h (π - θ) = - h θ := by sorry
