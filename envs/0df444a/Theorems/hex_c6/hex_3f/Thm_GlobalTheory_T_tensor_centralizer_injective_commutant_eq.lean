-- Prove2me | Theorems.hex_c6.hex_3f.Thm_GlobalTheory_T_tensor_centralizer_injective_commutant_eq
-- name    : GlobalTheory.T.tensor_centralizer_injective_commutant_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:41.018822+00:00
-- url     : https://prove2.me/theorems/c63fea33-0d0e-4bf1-9d3b-7c1ddbd51ef2
-- title:
--   T: tensor centralizer injective commutant eq
-- statement:
--   The T construction uses the tensor centralizer injective commutant eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCentralizerInjectiveCommutantEqStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCentralizerInjectiveCommutantEqStatement.lean#L6-L10

import Mathlib
import Definitions.hex_4c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCentralizerInjectiveCommutantEq
import Mathlib
import Definitions.hex_61.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCentralizerInjectiveCommutantEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensor_centralizer_injective_commutant_eq : ∀ (K : Type) [Field K] [Algebra ℚ K] (C : Type) [Ring C] [Algebra ℚ C] (y : C),
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) (Subalgebra.centralizer ℚ ({y} : Set C)).val) ∧
    ∀ w : K ⊗[ℚ] C, Commute w ((1 : K) ⊗ₜ[ℚ] y) → ∃ w' : K ⊗[ℚ] (Subalgebra.centralizer ℚ ({y} : Set C)),
      Algebra.TensorProduct.map (AlgHom.id K K) (Subalgebra.centralizer ℚ ({y} : Set C)).val w' = w := by sorry
