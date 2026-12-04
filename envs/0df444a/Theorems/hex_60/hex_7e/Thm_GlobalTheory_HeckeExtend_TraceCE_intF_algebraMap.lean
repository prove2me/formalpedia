-- Prove2me | Theorems.hex_60.hex_7e.Thm_GlobalTheory_HeckeExtend_TraceCE_intF_algebraMap
-- name    : GlobalTheory.HeckeExtend.TraceCE.intF_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:15:08.418521+00:00
-- url     : https://prove2.me/theorems/607e1ff0-a494-5ba6-988a-8df401f8f343
-- title:
--   Trace CE: int F algebra Map
-- statement:
--   The Trace CE construction uses the int F algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSmulMemAdelesFiniteMultipleOfTensorCongru.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSmulMemAdelesFiniteMultipleOfTensorCongru.lean#L43-L45

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_23.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongru
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.TraceCE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeExtend.TraceCE.intF_algebraMap (t : 𝓞 F) : algebraMap F (AF F) (t : F) ∈ intF F 1 := by sorry
