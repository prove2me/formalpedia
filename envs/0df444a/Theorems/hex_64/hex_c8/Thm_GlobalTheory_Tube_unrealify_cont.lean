-- Prove2me | Theorems.hex_64.hex_c8.Thm_GlobalTheory_Tube_unrealify_cont
-- name    : GlobalTheory.Tube.unrealify_cont
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:35:58.222465+00:00
-- url     : https://prove2.me/theorems/64c81fc8-907b-558a-a666-b1344fa1247b
-- title:
--   Tube: unrealify cont
-- statement:
--   The Tube construction uses the unrealify cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarVolumeThinTubeUnitaryProductAsymptotic.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarVolumeThinTubeUnitaryProductAsymptotic.lean#L17-L22

import Mathlib
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_f7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLieEUnitaryGroupIffOfInvolutiveStatement
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProductChartTangentEquivBallVolumeStatement
import Definitions.hex_38.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntryStatement
import Definitions.hex_7b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArcStatement
import Definitions.hex_01.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThinUnitaryTubeVolumeLimitArithStatement
import Definitions.hex_20.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptotic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Tube

theorem GlobalTheory.Tube.unrealify_cont {m : ℕ} : Continuous (unrealify (m := m)) := by sorry
