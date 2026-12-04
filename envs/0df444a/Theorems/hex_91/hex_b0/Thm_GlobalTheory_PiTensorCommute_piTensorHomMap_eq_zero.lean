-- Prove2me | Theorems.hex_91.hex_b0.Thm_GlobalTheory_PiTensorCommute_piTensorHomMap_eq_zero
-- name    : GlobalTheory.PiTensorCommute.piTensorHomMap_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:35:25.6126+00:00
-- url     : https://prove2.me/theorems/91b0bc7b-94d7-57f0-8cd9-38e815e27e4e
-- title:
--   Pi Tensor Commute: pi Tensor Hom Map eq zero
-- statement:
--   The Pi Tensor Commute construction uses the pi Tensor Hom Map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L55-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L55-L86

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
variable {ι : Type} [Fintype ι]
variable {V W : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]

theorem GlobalTheory.PiTensorCommute.piTensorHomMap_eq_zero [∀ τ, FiniteDimensional ℂ (V τ)]
    (z : PiTensorProduct ℂ (fun σ => V σ →ₗ[ℂ] W σ))
    (hz : PiTensorProduct.piTensorHomMap z = 0) : z = 0 := by sorry
