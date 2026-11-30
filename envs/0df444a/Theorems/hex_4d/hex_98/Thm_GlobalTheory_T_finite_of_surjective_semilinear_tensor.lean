-- Prove2me | Theorems.hex_4d.hex_98.Thm_GlobalTheory_T_finite_of_surjective_semilinear_tensor
-- name    : GlobalTheory.T.finite_of_surjective_semilinear_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:27.807233+00:00
-- url     : https://prove2.me/theorems/4d9899b3-0f4c-4943-8da0-1ba65c17a7e7
-- title:
--   T: finite of surjective semilinear tensor
-- statement:
--   The T construction uses the finite of surjective semilinear tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfSurjectiveTensorSemilinearStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfSurjectiveTensorSemilinearStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjectiveTensorSemilinear
import Mathlib
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjectiveTensorSemilinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_of_surjective_semilinear_tensor : ∀ (Λ : Type) [CommRing Λ] (k : Type) [Field k] (π : Λ →+* k) (O : Type) [CommRing O] (M : Type 1) [AddCommGroup M] [Module Λ M] [Module (Λ ⊗[ℤ] O) M] [IsScalarTower Λ (Λ ⊗[ℤ] O) M], Module.Finite Λ M → ∀ (N : Type 1) [AddCommGroup N] [Module (k ⊗[ℤ] O) N] (f : M →ₛₗ[(Algebra.TensorProduct.map π.toIntAlgHom (AlgHom.id ℤ O)).toRingHom] N), Function.Surjective f → Module.Finite (k ⊗[ℤ] O) N := by sorry
