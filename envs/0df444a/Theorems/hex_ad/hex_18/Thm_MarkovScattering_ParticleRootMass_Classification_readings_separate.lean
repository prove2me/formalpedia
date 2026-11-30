-- Prove2me | Theorems.hex_ad.hex_18.Thm_MarkovScattering_ParticleRootMass_Classification_readings_separate
-- name    : MarkovScattering.ParticleRootMass.Classification.readings_separate
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:27:53.584635+00:00
-- url     : https://prove2.me/theorems/ad1866b5-3ac7-58b8-b7f8-fb9d0d65aee6
-- title:
--   Electric and diagonal colour readings separate all D5 doublet ports
-- statement:
--   Within one orientation of the model's even-sign D5 weight set, two weak-doublet ports are equal if their electric reading and both diagonal colour readings coincide.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassClassification.lean#L24-L24

import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

theorem MarkovScattering.ParticleRootMass.Classification.readings_separate : ∀ x y : Port, (∀ k, reading x k = reading y k) → x = y := by sorry
