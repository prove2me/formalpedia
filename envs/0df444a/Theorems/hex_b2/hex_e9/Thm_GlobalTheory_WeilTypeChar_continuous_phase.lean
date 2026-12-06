-- Prove2me | Theorems.hex_b2.hex_e9.Thm_GlobalTheory_WeilTypeChar_continuous_phase
-- name    : GlobalTheory.WeilTypeChar.continuous_phase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:09:06.714614+00:00
-- url     : https://prove2.me/theorems/b2e917f1-bb8f-56df-a5a8-1c9a5d9a4511
-- title:
--   Weil Type Char: continuous phase
-- statement:
--   The Weil Type Char construction uses the continuous phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHeckeCharacterPhaseTypeCm.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHeckeCharacterPhaseTypeCm.lean#L35-L44

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
import Definitions.hex_3b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationTranslation
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeUnitPhaseProdEqOneOfCongruentOneStatement
import Definitions.hex_17.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIdeleSubgroupCongruenceModQStatement
import Definitions.hex_48.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterPhaseTypeCm
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase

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
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilTypeChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilTypeChar.continuous_phase : Continuous phase := by sorry
