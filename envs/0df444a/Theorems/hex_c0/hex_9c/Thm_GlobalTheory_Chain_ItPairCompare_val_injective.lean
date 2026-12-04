-- Prove2me | Theorems.hex_c0.hex_9c.Thm_GlobalTheory_Chain_ItPairCompare_val_injective
-- name    : GlobalTheory.Chain.ItPairCompare.val_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:57:38.923152+00:00
-- url     : https://prove2.me/theorems/c09ce4c0-0209-5bde-9098-e5ac53e0bb1c
-- title:
--   It Pair Compare: val injective
-- statement:
--   The It Pair Compare construction uses the val injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L260-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L260-L291

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective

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

theorem GlobalTheory.Chain.ItPairCompare.val_injective (j : ℕ) : Function.Injective (val P j) := by sorry
