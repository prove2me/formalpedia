-- Prove2me | Theorems.hex_a8.hex_dd.Thm_MarkovScattering_ParticleRootMass_Classification_weak_blind_iff
-- name    : MarkovScattering.ParticleRootMass.Classification.weak_blind_iff
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:27:54.012528+00:00
-- url     : https://prove2.me/theorems/a8dd7bda-7d9e-5e28-a696-a5e96ce2da4f
-- title:
--   Weak-reflection invariance reduces four D5 family blocks to two
-- statement:
--   For a family block assignment on the model's four channels, invariance under the selected weak-port reflection is equivalent to equality of the up and down blocks and equality of the charged-lepton and neutral-lepton blocks.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassClassification.lean#L120-L130

import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

theorem MarkovScattering.ParticleRootMass.Classification.weak_blind_iff (F : Channel → Mix) :
    (∀ x : Port, F (channel (weakSwap x).1) = F (channel x.1)) ↔
      F .up = F .down ∧ F .chargedLepton = F .neutralLepton := by sorry
