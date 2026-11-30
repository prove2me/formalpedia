-- Prove2me | Theorems.hex_8b.hex_c8.Thm_GlobalTheory_TamOne_IntLocComplete_isAdicComplete
-- name    : GlobalTheory.TamOne.IntLocComplete.isAdicComplete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:45.669552+00:00
-- url     : https://prove2.me/theorems/8bc87707-3135-5761-9e1c-f5b0411ebb26
-- title:
--   Int Loc Complete: is Adic Complete
-- statement:
--   The Int Loc Complete construction uses the is Adic Complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteLocalExtensionIdeal.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteLocalExtensionIdeal.lean#L81-L88

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteLocalExtensionIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IntLocComplete
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] ovAlg

theorem GlobalTheory.TamOne.IntLocComplete.isAdicComplete : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E →
    ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      IsAdicComplete ((extIdeal v).map (intLocIncl (E := E) v)) (intLoc (maximalRealSubfield E) E v) := by sorry
