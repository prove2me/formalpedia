-- Prove2me | Theorems.hex_af.hex_0b.Thm_GlobalTheory_T_isFractionRing_tensor_of_fraction_fields
-- name    : GlobalTheory.T.isFractionRing_tensor_of_fraction_fields
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:33:58.477902+00:00
-- url     : https://prove2.me/theorems/af0bfe2f-1dc0-57de-bac4-aff2fe93bd1a
-- title:
--   T: is Fraction Ring tensor of fraction fields
-- statement:
--   The T construction uses the is Fraction Ring tensor of fraction fields property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFractionRingTensorOfFractionFieldsStatement.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFractionRingTensorOfFractionFieldsStatement.lean#L6-L19

import Mathlib
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingTensorOfFractionFields
import Mathlib
import Definitions.hex_96.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingTensorOfFractionFieldsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFractionRing_tensor_of_fraction_fields : ∀ {k R B K κ L : Type} [Field k] [CommRing R] [CommRing B] [Field K] [Field κ]
    [Field L] [Algebra k R] [Algebra k B] [Algebra k K] [Algebra k κ] [Algebra R K] [Algebra B κ]
    [IsScalarTower k R K] [IsScalarTower k B κ] [IsFractionRing R K] [IsFractionRing B κ]
    [Algebra (K ⊗[k] κ) L] [IsFractionRing (K ⊗[k] κ) L],
    Function.Injective ((algebraMap (K ⊗[k] κ) L).comp (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k R K) (IsScalarTower.toAlgHom k B κ)).toRingHom) ∧
    ∀ z : L, ∃ x y : R ⊗[k] B,
      (algebraMap (K ⊗[k] κ) L).comp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k R K) (IsScalarTower.toAlgHom k B κ)).toRingHom y ≠ 0 ∧
      z * (algebraMap (K ⊗[k] κ) L).comp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k R K) (IsScalarTower.toAlgHom k B κ)).toRingHom y =
      (algebraMap (K ⊗[k] κ) L).comp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k R K) (IsScalarTower.toAlgHom k B κ)).toRingHom x := by sorry
