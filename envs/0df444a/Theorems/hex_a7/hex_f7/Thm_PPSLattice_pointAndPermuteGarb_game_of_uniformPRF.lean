-- Prove2me | Theorems.hex_a7.hex_f7.Thm_PPSLattice_pointAndPermuteGarb_game_of_uniformPRF
-- name    : PPSLattice.pointAndPermuteGarb_game_of_uniformPRF
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T03:00:52.26425+00:00
-- url     : https://prove2.me/theorems/a7f7c567-e53e-5096-8e0e-18c2cdfe676c
-- title:
--   Adaptive point-and-permute garbling from a uniform PRF
-- statement:
--   A polynomial-time evaluation family with uniform adaptive PRF security yields negligible distinguishing advantage in the published point-and-permute garbling game.
-- source:
--   Goyal–Yadugiri lattice-based broadcast encryption mission, blind garbling primitive used by Corollary 4.30.

import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic

set_option autoImplicit false

theorem PPSLattice.pointAndPermuteGarb_game_of_uniformPRF (F : GarbRows.PRFFamily)
    (hPoly : Poly (fun w : Str => List.ofFn
      (F (BeyondDS.decNat ((BeyondDS.untup w).getD 0 []))
        (GarbRows.readLabel (BeyondDS.decNat ((BeyondDS.untup w).getD 0 [])) ((BeyondDS.untup w).getD 1 []))
        ((BeyondDS.untup w).getD 2 [])))) (hSecure : UniformPRF.Secure F) :
    ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible
      (fun n => |(((GarbRows.publicScheme F).game A n) true).toReal - 1 / 2|) := by sorry
