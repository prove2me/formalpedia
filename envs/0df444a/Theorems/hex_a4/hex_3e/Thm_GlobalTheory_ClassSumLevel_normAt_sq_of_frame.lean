-- Prove2me | Theorems.hex_a4.hex_3e.Thm_GlobalTheory_ClassSumLevel_normAt_sq_of_frame
-- name    : GlobalTheory.ClassSumLevel.normAt_sq_of_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:00:42.491397+00:00
-- url     : https://prove2.me/theorems/a43e3dd4-75d0-5425-b4d7-8387bddbb747
-- title:
--   Class Sum Level: norm At sq of frame
-- statement:
--   The Class Sum Level construction uses the norm At sq of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumLeFrameNormSqGoodPart.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumLeFrameNormSqGoodPart.lean#L11-L23

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_cc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPartLevelFormInfinitePlaceEqClassSumStatement
import Definitions.hex_b0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIdempotentMulLevelProjMulGoodPartEqStatement
import Definitions.hex_f9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlaceStatement
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumPrincipalLevelEqCardMulClassSumStatement
import Definitions.hex_70.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumLeFrameNormSqGoodPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder

theorem GlobalTheory.ClassSumLevel.normAt_sq_of_frame {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) K) (X0 : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (v : InfinitePlace K)
    (F : Fin n → K) (h2 : ((X0 v)⁻¹).conjTranspose * (X0 v)⁻¹ = H.map v.embedding) :
    ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin n)) X0 v F ^ 2 : ℝ) : ℂ) =
      star (fun i => v.embedding (F i)) ⬝ᵥ (H.map v.embedding *ᵥ fun i => v.embedding (F i)) := by sorry
