-- Prove2me | Theorems.hex_d7.hex_e8.Thm_GlobalTheory_Harm_HighestUnique_eval_mul_prod_eq
-- name    : GlobalTheory.Harm.HighestUnique.eval_mul_prod_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:45:50.60282+00:00
-- url     : https://prove2.me/theorems/d7e889e5-a07d-530d-a702-39334f61b904
-- title:
--   Highest Unique: eval mul prod eq
-- statement:
--   The Highest Unique construction uses the eval mul prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsEqMulProdMinors.lean#L33-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsEqMulProdMinors.lean#L33-L63

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]

theorem GlobalTheory.Harm.HighestUnique.eval_mul_prod_eq {J : Type*} [Fintype J] (B : J → Set σ)
    (hB : ∀ i j, i ≠ j → ∀ s ∈ B i, s ∉ B j) (D : J → MvPolynomial σ K)
    (hD : ∀ j (x x' : σ → K), (∀ s ∈ B j, x s = x' s) → eval x (D j) = eval x' (D j))
    (P : MvPolynomial σ K) (hP : ∀ j, ∃ Q : MvPolynomial σ K, (∀ s ∈ B j, s ∉ Q.vars) ∧ P = Q * D j)
    (hv : ∀ s ∈ P.vars, ∃ j, s ∈ B j) (x₀ x : σ → K) :
    eval x P * ∏ j, eval x₀ (D j) = eval x₀ P * ∏ j, eval x (D j) := by sorry
