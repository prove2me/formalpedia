-- Prove2me | Theorems.hex_62.hex_ef.Thm_GlobalTheory_T_mul_tensor_injective_of_flat_baseChange_ker_inf
-- name    : GlobalTheory.T.mul_tensor_injective_of_flat_baseChange_ker_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:43:30.568221+00:00
-- url     : https://prove2.me/theorems/62ef9cb0-550d-5d4c-a9cb-0a2d083b96ce
-- title:
--   T: mul tensor injective of flat base Change ker inf
-- statement:
--   The T construction uses the mul tensor injective of flat base Change ker inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulTensorInjectiveOfFlatBaseChangeKerInfStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulTensorInjectiveOfFlatBaseChangeKerInfStatement.lean#L6-L7

import Mathlib
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTensorInjectiveOfFlatBaseChangeKerInf
import Mathlib
import Definitions.hex_cb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTensorInjectiveOfFlatBaseChangeKerInfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mul_tensor_injective_of_flat_baseChange_ker_inf : ∀ (P R₂ B B₂ : Type) [CommRing P] [CommRing R₂] [CommRing B] [CommRing B₂] [Algebra P B] (K₁ : Ideal P) (f₂ : P →+* R₂) (a₂ : R₂ →+* B₂) (c₂ : B →+* B₂), Function.Surjective f₂ → Function.Surjective c₂ → c₂.comp (algebraMap P B) = a₂.comp f₂ → RingHom.ker c₂ = (RingHom.ker f₂).map (algebraMap P B) → K₁ ⊓ RingHom.ker f₂ = ⊥ → a₂.Flat → Function.Injective (TensorProduct.lift ((LinearMap.lsmul P B).comp K₁.subtype)) := by sorry
