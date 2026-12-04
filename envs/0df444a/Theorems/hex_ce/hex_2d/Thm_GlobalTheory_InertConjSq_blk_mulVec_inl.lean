-- Prove2me | Theorems.hex_ce.hex_2d.Thm_GlobalTheory_InertConjSq_blk_mulVec_inl
-- name    : GlobalTheory.InertConjSq.blk_mulVec_inl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:45:11.017605+00:00
-- url     : https://prove2.me/theorems/ce2d6a13-7807-5c9e-9b2d-3782dee8c85c
-- title:
--   Inert Conj Sq: blk mul Vec inl
-- statement:
--   The Inert Conj Sq construction uses the blk mul Vec inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalConjToSquareInertPlace.lean#L284-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalConjToSquareInertPlace.lean#L284-L286

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_1a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnipotentRadicalConjToSquareInertPlace
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open Matrix GlobalTheory.InertDbl
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertConjSq.blk_mulVec_inl (d : ℕ) (x y : AE F E) (z : Fin d ⊕ Fin d → AE F E) :
    (fun i => (blk d x y *ᵥ z) (Sum.inl i)) = x • (fun i => z (Sum.inl i)) + y • (fun i => z (Sum.inr i)) := by sorry
