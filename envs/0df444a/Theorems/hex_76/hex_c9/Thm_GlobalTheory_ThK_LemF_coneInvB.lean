-- Prove2me | Theorems.hex_76.hex_c9.Thm_GlobalTheory_ThK_LemF_coneInvB
-- name    : GlobalTheory.ThK.LemF.coneInvB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:52:45.732976+00:00
-- url     : https://prove2.me/theorems/76c96cba-99a7-5c79-970e-633916b2097d
-- title:
--   Lem F: cone Inv B
-- statement:
--   The Lem F construction uses the cone Inv B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeInvarianceSecondOfHyp.lean#L73-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeInvarianceSecondOfHyp.lean#L73-L87

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_74.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartCaseBStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBThirdStatement
import Definitions.hex_b2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBFourthStatement
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseBStatement
import Definitions.hex_42.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceSecondOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LemF.coneInvB (hPr : GlobalTheory.FunPr.Hypotheses₂) : ConeInvB := by sorry
