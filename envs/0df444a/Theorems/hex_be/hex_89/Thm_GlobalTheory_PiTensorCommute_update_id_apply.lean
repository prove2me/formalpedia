-- Prove2me | Theorems.hex_be.hex_89.Thm_GlobalTheory_PiTensorCommute_update_id_apply
-- name    : GlobalTheory.PiTensorCommute.update_id_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:23:18.589414+00:00
-- url     : https://prove2.me/theorems/be8928ae-59c0-5ce4-9776-b5bfd4622ea3
-- title:
--   Pi Tensor Commute: update id apply
-- statement:
--   The Pi Tensor Commute construction uses the update id apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L197-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L197-L204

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

theorem GlobalTheory.PiTensorCommute.update_id_apply {N : ι → Type} [∀ σ, AddCommGroup (N σ)] [∀ σ, Module ℂ (N σ)]
    (τ : ι) (f : N τ →ₗ[ℂ] N τ) (t : ∀ σ, N σ) :
    (fun σ => Function.update (fun σ => (LinearMap.id : N σ →ₗ[ℂ] N σ)) τ f σ (t σ)) =
      Function.update t τ (f (t τ)) := by sorry
