-- Prove2me | Theorems.hex_d0.hex_97.Thm_GlobalTheory_T_exists_tensor_eq_of_fixed_by_algEquiv
-- name    : GlobalTheory.T.exists_tensor_eq_of_fixed_by_algEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:53.32247+00:00
-- url     : https://prove2.me/theorems/d09725aa-522b-591c-b40f-38b12d4fd4ac
-- title:
--   T: exists tensor eq of fixed by alg Equiv
-- statement:
--   The T construction uses the exists tensor eq of fixed by alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorExistsOfGaloisFixedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorExistsOfGaloisFixedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_92.hex_69.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorExistsOfGaloisFixed
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_ea.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorExistsOfGaloisFixedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_tensor_eq_of_fixed_by_algEquiv : ∀ (F M E K : Type) [Field F] [CharZero F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E] [FiniteDimensional M E] [IsGalois M E] [CommRing K] [Algebra F K] (y : K ⊗[F] E), (∀ h : E ≃ₐ[M] E, Algebra.TensorProduct.map (AlgHom.id K K) ((h.restrictScalars F : E ≃ₐ[F] E) : E →ₐ[F] E) y = y) → ∃ z : K ⊗[F] M, Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F M E) z = y := by sorry
