-- Prove2me | Theorems.hex_70.hex_93.Thm_Formalism_IndefR_Eqv_G5_af_facts
-- name    : Formalism.IndefR.Eqv.G5.af_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:47:29.511423+00:00
-- url     : https://prove2.me/theorems/70931a7f-f923-5f51-82a8-f89f7df01e01
-- title:
--   G5: af facts
-- statement:
--   The G5 construction uses the af facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NumFieldHosCountable.lean#L197-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NumFieldHosCountable.lean#L197-L205

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5

theorem Formalism.IndefR.Eqv.G5.af_facts (F : Type) [Field F] [NumberField F] :
    T2Space (AF F) ∧ LocallyCompactSpace (AF F) ∧ SecondCountableTopology (AF F) := by sorry
