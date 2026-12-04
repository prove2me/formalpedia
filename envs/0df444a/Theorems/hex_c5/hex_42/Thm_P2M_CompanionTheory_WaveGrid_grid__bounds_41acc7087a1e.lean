-- Prove2me | Theorems.hex_c5.hex_42.Thm_P2M_CompanionTheory_WaveGrid_grid__bounds_41acc7087a1e
-- name    : P2M_CompanionTheory_WaveGrid_grid__bounds_41acc7087a1e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:50:58.041055+00:00
-- url     : https://prove2.me/theorems/c5427e1e-91cd-5746-97d8-12e09a10a64d
-- title:
--   P2 M Companion Theory Wave Grid grid  bounds 41acc7087a1e: P2 M Companion Theory Wave Grid grid  bounds 41acc7087a1e
-- statement:
--   The P2 M Companion Theory Wave Grid grid  bounds 41acc7087a1e construction uses the P2 M Companion Theory Wave Grid grid  bounds 41acc7087a1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/GridsText.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/GridsText.lean#L65-L68

import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_b2.hex_ad.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FourLeOfFive
import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_1b.hex_d6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GridsText
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem P2M_CompanionTheory_WaveGrid_grid__bounds_41acc7087a1e (p : KB.Pl P Wp Wq) (b CT : ℝ) (hb : 3 ≤ b) (hCT : 0 ≤ CT)
    (hTT : b ^ (-(CT * ((2 * P.r + 2 : ℕ) : ℝ))) ≤ P.T * P.T') :
    1 ≤ gridΛ P b (3 * (P.r + 1)) ∧ gridΛ P b (3 * (P.r + 1)) ≤ b ^ ((6 + CT) * ((2 * P.r + 2 : ℕ) : ℝ)) := by sorry

alias «CompanionTheory».«WaveGrid».«gridΛ_bounds» := P2M_CompanionTheory_WaveGrid_grid__bounds_41acc7087a1e
