-- Prove2me | Theorems.hex_5f.hex_2a.Thm_GlobalTheory_T_isLocalAt_completionIntegers_chosenUniformiser
-- name    : GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:38:01.292488+00:00
-- url     : https://prove2.me/theorems/5f2aa4d8-4c0f-5f9b-8910-2a686146d188
-- title:
--   T: is Local At completion Integers chosen Uniformiser
-- statement:
--   The T construction uses the is Local At completion Integers chosen Uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLocalAtCompletionIntegersChosenUniformiserStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLocalAtCompletionIntegersChosenUniformiserStatement.lean#L8-L9

import Mathlib
import Definitions.hex_83.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalAtCompletionIntegersChosenUniformiser
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalAtCompletionIntegersChosenUniformiserStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLocalAt_completionIntegers_chosenUniformiser : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)), IsLocalAt (OP P) ((piP P : (P.adicCompletion L)ˣ) : P.adicCompletion L) := by sorry
