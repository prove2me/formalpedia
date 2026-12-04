-- Prove2me | Theorems.hex_c3.hex_81.Thm_GlobalTheory_InertConjSq_scalar_ids
-- name    : GlobalTheory.InertConjSq.scalar_ids
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:44:38.143494+00:00
-- url     : https://prove2.me/theorems/c381eec5-5d39-5501-8c65-8a7386e7e76a
-- title:
--   Inert Conj Sq: scalar ids
-- statement:
--   The Inert Conj Sq construction uses the scalar ids property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalConjToSquareInertPlace.lean#L54-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalConjToSquareInertPlace.lean#L54-L93

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_1a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnipotentRadicalConjToSquareInertPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertConjSq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertConjSq.scalar_ids (σ : E →ₐ[F] E) (X Y e h bq cq : AF F) (A : AE F E)
    (he : e * e = e) (hX : e * X = X) (hY : e * Y = Y) (hN : X * X - bq * X * Y + cq * Y * Y = h * e)
    (h2 : 2 * h = 1) (hA : A * A + algebraMap (AF F) (AE F E) bq * A + algebraMap (AF F) (AE F E) cq = 0)
    (hcA : cA σ A = -algebraMap (AF F) (AE F E) bq - A) :
    let ι := algebraMap (AF F) (AE F E)
    let Z := ι X + ι Y * A
    let α := 1 - ι e + 3 * ι h * Z
    let β := -(ι h * Z)
    α * cA σ α - β * cA σ β = 1 ∧ α * cA σ β = β * cA σ α ∧ (α - β) - 2 * (α + β) = ι e - 1 := by sorry
