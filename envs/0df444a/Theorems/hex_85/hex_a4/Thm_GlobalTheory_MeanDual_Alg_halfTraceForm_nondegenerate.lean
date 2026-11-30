-- Prove2me | Theorems.hex_85.hex_a4.Thm_GlobalTheory_MeanDual_Alg_halfTraceForm_nondegenerate
-- name    : GlobalTheory.MeanDual.Alg.halfTraceForm_nondegenerate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:53:03.890208+00:00
-- url     : https://prove2.me/theorems/85a4e64a-d32a-4f0d-b006-9f089e5565ca
-- title:
--   Alg: half Trace Form nondegenerate
-- statement:
--   The Alg construction uses the half Trace Form nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsLatticeTraceDualAndTraceDualTraceDual.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsLatticeTraceDualAndTraceDualTraceDual.lean#L38-L41

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_d1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
noncomputable section
open GlobalTheory GlobalTheory.MeanDual GlobalTheory.MeanDual.Alg
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.MeanDual.Alg.halfTraceForm_nondegenerate : (halfTraceForm E j).Nondegenerate := by sorry
