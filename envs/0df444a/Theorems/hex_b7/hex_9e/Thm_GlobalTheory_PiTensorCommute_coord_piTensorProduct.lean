-- Prove2me | Theorems.hex_b7.hex_9e.Thm_GlobalTheory_PiTensorCommute_coord_piTensorProduct
-- name    : GlobalTheory.PiTensorCommute.coord_piTensorProduct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:23:10.470956+00:00
-- url     : https://prove2.me/theorems/b79e140c-50e2-50b9-ab6a-06554534f171
-- title:
--   Pi Tensor Commute: coord pi Tensor Product
-- statement:
--   The Pi Tensor Commute construction uses the coord pi Tensor Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L15-L21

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

theorem GlobalTheory.PiTensorCommute.coord_piTensorProduct {κ : ι → Type} (c : ∀ σ, Basis (κ σ) ℂ (M σ)) (p : ∀ σ, κ σ) :
    (Basis.piTensorProduct c).coord p =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ fun σ => (c σ).coord (p σ)) := by sorry
