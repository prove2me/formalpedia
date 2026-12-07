-- Prove2me | Theorems.hex_a7.hex_d2.Thm_GlobalTheory_T_haar_char_mul_conj_eq_abs
-- name    : GlobalTheory.T.haar_char_mul_conj_eq_abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:45.65164+00:00
-- url     : https://prove2.me/theorems/a7d21b6b-c28d-5db0-a3f2-39b8f864a25d
-- title:
--   T: haar char mul conj eq abs
-- statement:
--   The T construction uses the haar char mul conj eq abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarCharMulConjEqAbsStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarCharMulConjEqAbsStatement.lean#L11-L15

import Mathlib
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarCharMulConjEqAbs
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_1a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarCharMulConjEqAbsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_char_mul_conj_eq_abs : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ →
    ∀ [IsTopologicalRing (AE F E)] [LocallyCompactSpace (imA σ)] [MeasurableSpace (imA σ)] [BorelSpace (imA σ)]
      (l : (AE F E)ˣ) (L : imA σ ≃ₜ+ imA σ), (∀ b, (L b : AE F E) = l * cA σ l * b) → addEquivAddHaarChar L = absE F E l := by sorry
