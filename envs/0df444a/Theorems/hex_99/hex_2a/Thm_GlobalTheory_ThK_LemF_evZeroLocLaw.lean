-- Prove2me | Theorems.hex_99.hex_2a.Thm_GlobalTheory_ThK_LemF_evZeroLocLaw
-- name    : GlobalTheory.ThK.LemF.evZeroLocLaw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:24:41.508715+00:00
-- url     : https://prove2.me/theorems/992a2271-837c-590b-955e-e1b648510c2a
-- title:
--   Lem F: ev Zero Loc Law
-- statement:
--   The Lem F construction uses the ev Zero Loc Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalZeroLocalLawOfHyp.lean#L19-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalZeroLocalLawOfHyp.lean#L19-L97

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_ca.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroLocalLawOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.ThK.LemF.evZeroLocLaw : GlobalTheory.FunPr.Hypotheses₂ → EvZeroLocLaw := by sorry
