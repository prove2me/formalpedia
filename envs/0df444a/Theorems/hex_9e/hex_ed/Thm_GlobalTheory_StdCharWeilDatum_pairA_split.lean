-- Prove2me | Theorems.hex_9e.hex_ed.Thm_GlobalTheory_StdCharWeilDatum_pairA_split
-- name    : GlobalTheory.StdCharWeilDatum.pairA_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:21:15.218249+00:00
-- url     : https://prove2.me/theorems/9eedbe77-e144-5653-9fb2-38dc8c531a71
-- title:
--   Std Char Weil Datum: pair A split
-- statement:
--   The Std Char Weil Datum construction uses the pair A split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardTraceAddCharIsStandardCharOfAdmissibleCM.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardTraceAddCharIsStandardCharOfAdmissibleCM.lean#L38-L41

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.StdCharWeilDatum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.StdCharWeilDatum.pairA_split (x : AF F) : x = pairA F x.1 0 + pairA F 0 x.2 := by sorry
