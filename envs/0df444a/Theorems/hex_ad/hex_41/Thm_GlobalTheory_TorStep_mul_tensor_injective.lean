-- Prove2me | Theorems.hex_ad.hex_41.Thm_GlobalTheory_TorStep_mul_tensor_injective
-- name    : GlobalTheory.TorStep.mul_tensor_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:08.122044+00:00
-- url     : https://prove2.me/theorems/ad41a852-fbbd-431b-a611-67c0d631dbf4
-- title:
--   Tor Step: mul tensor injective
-- statement:
--   The Tor Step construction uses the mul tensor injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulTensorInjectiveOfFlatBaseChangeKerInf.lean#L8-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulTensorInjectiveOfFlatBaseChangeKerInf.lean#L8-L126

import Mathlib
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTensorInjectiveOfFlatBaseChangeKerInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TensorProduct
open GlobalTheory GlobalTheory.TorStep

theorem GlobalTheory.TorStep.mul_tensor_injective : ∀ (P R₂ B B₂ : Type) [CommRing P] [CommRing R₂] [CommRing B]
    [CommRing B₂] [Algebra P B] (K₁ : Ideal P) (f₂ : P →+* R₂) (a₂ : R₂ →+* B₂) (c₂ : B →+* B₂),
    Function.Surjective f₂ → Function.Surjective c₂ → c₂.comp (algebraMap P B) = a₂.comp f₂ →
    RingHom.ker c₂ = (RingHom.ker f₂).map (algebraMap P B) → K₁ ⊓ RingHom.ker f₂ = ⊥ →
    a₂.Flat → Function.Injective (TensorProduct.lift ((LinearMap.lsmul P B).comp K₁.subtype)) := by sorry
