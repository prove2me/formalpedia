-- Prove2me | Theorems.hex_49.hex_5f.Thm_P2M_CompanionTheory_WaveGrid_grid__le_ce736726f7bd
-- name    : P2M_CompanionTheory_WaveGrid_grid__le_ce736726f7bd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:33.335002+00:00
-- url     : https://prove2.me/theorems/495fbc98-2809-5c0c-babd-c87fa00340e9
-- title:
--   P2 M Companion Theory Wave Grid grid  le ce736726f7bd: P2 M Companion Theory Wave Grid grid  le ce736726f7bd
-- statement:
--   The P2 M Companion Theory Wave Grid grid  le ce736726f7bd construction uses the P2 M Companion Theory Wave Grid grid  le ce736726f7bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/FourLeOfFive.lean#L28-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/FourLeOfFive.lean#L28-L71

import Definitions.hex_ff.hex_9d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_Bridge
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Definitions.hex_04.hex_4f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_InterlacingGrids_ProgYInjective
import Definitions.hex_b2.hex_ad.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Finset GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid

theorem P2M_CompanionTheory_WaveGrid_grid__le_ce736726f7bd (P : M.Par) (b CT : ℝ) (N : ℕ) (hN : N ≤ 3 * (P.r + 1)) (hb : 3 ≤ b) (hCT : 0 ≤ CT)
    (hTT0 : 0 < P.T * P.T') (hTT : b ^ (-(CT * ((2 * P.r + 2 : ℕ) : ℝ))) ≤ P.T * P.T') :
    gridΛ P b N ≤ b ^ ((6 + CT) * ((2 * P.r + 2 : ℕ) : ℝ)) := by sorry

alias «CompanionTheory».«WaveGrid».«gridΛ_le» := P2M_CompanionTheory_WaveGrid_grid__le_ce736726f7bd
