-- Prove2me | Theorems.hex_6c.hex_78.Thm_GlobalTheory_ThK_LemF_evInvB_of_hypotheses
-- name    : GlobalTheory.ThK.LemF.evInvB_of_hypotheses
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:12:10.773305+00:00
-- url     : https://prove2.me/theorems/6c78eb19-2fee-54cd-a5f6-745f47553d7f
-- title:
--   Lem F: ev Inv B of hypotheses
-- statement:
--   The Lem F construction uses the ev Inv B of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalInvarianceSecondOfHyp.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalInvarianceSecondOfHyp.lean#L47-L69

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatibleStatement
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBUnipotentEvaluationStatement
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviEvaluationIdentityStatement
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceSecondOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.ThK.EvInvBPf

theorem GlobalTheory.ThK.LemF.evInvB_of_hypotheses : GlobalTheory.FunPr.Hypotheses₂ → EvInvB := by sorry
