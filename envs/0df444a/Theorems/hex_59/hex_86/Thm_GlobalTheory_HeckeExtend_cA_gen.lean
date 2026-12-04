-- Prove2me | Theorems.hex_59.hex_86.Thm_GlobalTheory_HeckeExtend_cA_gen
-- name    : GlobalTheory.HeckeExtend.cA_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:15:57.463672+00:00
-- url     : https://prove2.me/theorems/5986d1b7-29ee-54b5-a869-30e8cbeb9656
-- title:
--   Hecke Extend: c A gen
-- statement:
--   The Hecke Extend construction uses the c A gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntFOneMul.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntFOneMul.lean#L84-L88

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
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
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeExtend.cA_gen (σ : E →ₐ[F] E) (s : AF F) (o : 𝓞 E) :
    cA σ (algebraMap (AF F) (AF F ⊗[F] E) s * incAF F E o) =
      algebraMap (AF F) (AF F ⊗[F] E) s * incAF F E (σ o) := by sorry
