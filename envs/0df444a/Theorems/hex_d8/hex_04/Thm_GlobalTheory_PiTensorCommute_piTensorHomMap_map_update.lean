-- Prove2me | Theorems.hex_d8.hex_04.Thm_GlobalTheory_PiTensorCommute_piTensorHomMap_map_update
-- name    : GlobalTheory.PiTensorCommute.piTensorHomMap_map_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:47:27.282568+00:00
-- url     : https://prove2.me/theorems/d8049f36-aa50-5117-b5f0-6d64b1a1047b
-- title:
--   Pi Tensor Commute: pi Tensor Hom Map map update
-- statement:
--   The Pi Tensor Commute construction uses the pi Tensor Hom Map map update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L230-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L230-L259

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.PiTensorCommute
open Module
variable {ι : Type} [Fintype ι] [hdec : DecidableEq ι]
variable {V W : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]

theorem GlobalTheory.PiTensorCommute.piTensorHomMap_map_update (y : PiTensorProduct ℂ (fun σ => V σ →ₗ[ℂ] W σ)) (τ : ι)
    (p : (V τ →ₗ[ℂ] V τ) × (W τ →ₗ[ℂ] W τ)) :
    PiTensorProduct.piTensorHomMap
        (PiTensorProduct.map (Function.update (fun σ => LinearMap.id) τ (commDefect p)) y) =
      PiTensorProduct.piTensorHomMap y ∘ₗ
          PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : V σ →ₗ[ℂ] V σ)) τ p.1) -
        PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : W σ →ₗ[ℂ] W σ)) τ p.2) ∘ₗ
          PiTensorProduct.piTensorHomMap y := by sorry
