-- Prove2me | Theorems.hex_d5.hex_8e.Thm_GlobalTheory_Chain_ItPairCompare_step_rule
-- name    : GlobalTheory.Chain.ItPairCompare.step_rule
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:39.652932+00:00
-- url     : https://prove2.me/theorems/d58eddc4-0091-5f41-a3e9-a4957c3f0497
-- title:
--   It Pair Compare: step rule
-- statement:
--   The It Pair Compare construction uses the step rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L315-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L315-L360

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig shiftPar alV alW lamS lamT StepGap StepWeil VacVec fockOf)
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ItPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (P : HCParam R)

theorem GlobalTheory.Chain.ItPairCompare.step_rule (k : Fin R.m) (x : ℚ) (s : Bool) :
    (∃ y : Idx R (k + 1), val P _ y + P.e k = x ∧ sgn R _ y = s) ↔
      (x ∈ block R.t ∧ s = true) ∨ (0 < x ∧ ∃ y : Idx R k, val P _ y + P.e k = x ∧ sgn R _ y = s) ∨
        (x < 0 ∧ ∃ y : Idx R k, val P _ y + P.e k = x ∧ sgn R _ y = !s) := by sorry
