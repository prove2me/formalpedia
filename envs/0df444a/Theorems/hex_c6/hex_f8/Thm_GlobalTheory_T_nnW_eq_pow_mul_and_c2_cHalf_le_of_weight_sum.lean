-- Prove2me | Theorems.hex_c6.hex_f8.Thm_GlobalTheory_T_nnW_eq_pow_mul_and_c2_cHalf_le_of_weight_sum
-- name    : GlobalTheory.T.nnW_eq_pow_mul_and_c2_cHalf_le_of_weight_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:25:14.076162+00:00
-- url     : https://prove2.me/theorems/c6f878db-6e58-54d2-bb57-40e755cf911a
-- title:
--   T: nn W eq pow mul and c2 c Half le of weight sum
-- statement:
--   The T construction uses the nn W eq pow mul and c2 c Half le of weight sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/WeightNormalizerAndExponentsOfWeightSumStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/WeightNormalizerAndExponentsOfWeightSumStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ce.hex_11.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSum
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_17.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nnW_eq_pow_mul_and_c2_cHalf_le_of_weight_sum : ∀ (D : D7) (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (j : ℕ) (wL wF w : WeightFamilies.Wt D j) (k : ℕ), (∀ τ i, w.aP τ i = wF.aP τ i + k * wL.aP τ i) → (∀ τ i, w.aM τ i = wF.aM τ i + k * wL.aM τ i) → nnW B hinj EX w = nnW B hinj EX wL ^ k * nnW B hinj EX wF ∧ c2 D w ≤ k * c2 D wL + c2 D wF ∧ Formalism.MainNotions.DIV.Cons.cHalf w ≤ k * Formalism.MainNotions.DIV.Cons.cHalf wL + Formalism.MainNotions.DIV.Cons.cHalf wF := by sorry
