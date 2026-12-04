-- Prove2me | Theorems.hex_71.hex_54.Thm_GlobalTheory_PiTensorCommute_eq_zero_of_forall_dualDistrib
-- name    : GlobalTheory.PiTensorCommute.eq_zero_of_forall_dualDistrib
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:36:16.765253+00:00
-- url     : https://prove2.me/theorems/715471e0-8e99-59dd-ba2a-3e688b112627
-- title:
--   Pi Tensor Commute: eq zero of forall dual Distrib
-- statement:
--   The Pi Tensor Commute construction uses the eq zero of forall dual Distrib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L23-L31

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
variable {ι : Type} [Fintype ι] {M : ι → Type} [∀ σ, AddCommGroup (M σ)] [∀ σ, Module ℂ (M σ)]

theorem GlobalTheory.PiTensorCommute.eq_zero_of_forall_dualDistrib (x : PiTensorProduct ℂ M)
    (h : ∀ f : ∀ σ, Module.Dual ℂ (M σ),
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f) x = 0) : x = 0 := by sorry
