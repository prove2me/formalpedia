-- Prove2me | Theorems.hex_7b.hex_75.Thm_GlobalTheory_PiTensorCommute_apply_lift_sliceML
-- name    : GlobalTheory.PiTensorCommute.apply_lift_sliceML
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:36:42.568611+00:00
-- url     : https://prove2.me/theorems/7b75f1a0-a794-5803-b59c-fc46fb2af123
-- title:
--   Pi Tensor Commute: apply lift slice ML
-- statement:
--   The Pi Tensor Commute construction uses the apply lift slice ML property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L181-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L181-L195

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
variable {M : ι → Type} [∀ σ, AddCommGroup (M σ)] [∀ σ, Module ℂ (M σ)]

theorem GlobalTheory.PiTensorCommute.apply_lift_sliceML (ψ : ∀ σ, Module.Dual ℂ (M σ)) (τ : ι) (χ : Module.Dual ℂ (M τ))
    (y : PiTensorProduct ℂ M) :
    χ (PiTensorProduct.lift (sliceML ψ τ) y) =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ (Function.update ψ τ χ)) y := by sorry
