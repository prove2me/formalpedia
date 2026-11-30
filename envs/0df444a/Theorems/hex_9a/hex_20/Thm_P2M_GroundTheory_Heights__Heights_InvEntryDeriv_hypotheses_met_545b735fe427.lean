-- Prove2me | Theorems.hex_9a.hex_20.Thm_P2M_GroundTheory_Heights__Heights_InvEntryDeriv_hypotheses_met_545b735fe427
-- name    : P2M_GroundTheory_Heights__Heights_InvEntryDeriv_hypotheses_met_545b735fe427
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:01:09.525534+00:00
-- url     : https://prove2.me/theorems/9a203240-c340-5d79-a614-4ace3de3a07b
-- title:
--   P2 M Ground Theory Heights  Heights Inv Entry Deriv hypotheses met 545b735fe427: P2 M Ground Theory Heights  Heights Inv Entry Deriv hypotheses met 545b735fe427
-- statement:
--   The P2 M Ground Theory Heights  Heights Inv Entry Deriv hypotheses met 545b735fe427 construction uses the P2 M Ground Theory Heights  Heights Inv Entry Deriv hypotheses met 545b735fe427 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/StatementsBounds.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/StatementsBounds.lean#L85-L90

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_91.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_BoundsY
import Definitions.hex_4d.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Bounds
import Definitions.hex_f6.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_InvEntryDeriv_hypotheses_met_545b735fe427 :
    ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      ∀ j l : Fin 2, DifferentiableAt ℝ (fun q : ℝ => (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) q j l) 0 ∧
        ‖fderiv ℝ (fun q : ℝ => (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) q j l) 0‖ ≤ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«InvEntryDeriv».«hypotheses_met» := P2M_GroundTheory_Heights__Heights_InvEntryDeriv_hypotheses_met_545b735fe427
