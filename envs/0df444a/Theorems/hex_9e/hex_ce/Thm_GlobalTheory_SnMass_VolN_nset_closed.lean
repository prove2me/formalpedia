-- Prove2me | Theorems.hex_9e.hex_ce.Thm_GlobalTheory_SnMass_VolN_nset_closed
-- name    : GlobalTheory.SnMass.VolN.nset_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:40:14.575001+00:00
-- url     : https://prove2.me/theorems/9eceb387-9f04-4c32-8be4-7b8c3a094326
-- title:
--   Vol N: nset closed
-- statement:
--   The Vol N construction uses the nset closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PiUnipotentModelMeasurableFullMeasure.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PiUnipotentModelMeasurableFullMeasure.lean#L8-L19

import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinatesStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PiUnipotentModelMeasurableFullMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN

theorem GlobalTheory.SnMass.VolN.nset_closed (k r : ℕ) : IsClosed {y : Mt k r | Matrix.of y ∈ Nset k r} := by sorry
