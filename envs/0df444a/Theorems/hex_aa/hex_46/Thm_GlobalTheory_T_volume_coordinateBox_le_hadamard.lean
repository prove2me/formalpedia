-- Prove2me | Theorems.hex_aa.hex_46.Thm_GlobalTheory_T_volume_coordinateBox_le_hadamard
-- name    : GlobalTheory.T.volume_coordinateBox_le_hadamard
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:39:44.551238+00:00
-- url     : https://prove2.me/theorems/aa46d9ca-ad67-4c7b-9249-4975efcbea1b
-- title:
--   T: volume coordinate Box le hadamard
-- statement:
--   The T construction uses the volume coordinate Box le hadamard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeCoordinateBoxLeHadamardStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeCoordinateBoxLeHadamardStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeCoordinateBoxLeHadamard
import Mathlib
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_59.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeCoordinateBoxLeHadamardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.volume_coordinateBox_le_hadamard : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : Type) [Fintype K] (w : K → V) (t : ℝ), 0 ≤ t → Fintype.card K = Module.finrank ℝ V → MeasureTheory.volume {y : V | ∃ c : K → ℝ, (∀ k, |c k| ≤ t) ∧ y = ∑ k, c k • w k} ≤ ENNReal.ofReal ((2 * t) ^ Fintype.card K * ∏ k, ‖w k‖) := by sorry
