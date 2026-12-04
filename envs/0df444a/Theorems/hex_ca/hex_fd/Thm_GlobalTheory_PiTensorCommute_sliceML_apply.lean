-- Prove2me | Theorems.hex_ca.hex_fd.Thm_GlobalTheory_PiTensorCommute_sliceML_apply
-- name    : GlobalTheory.PiTensorCommute.sliceML_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:23:38.985897+00:00
-- url     : https://prove2.me/theorems/cafd0e29-2fcb-59a7-a441-a015c78038e9
-- title:
--   Pi Tensor Commute: slice ML apply
-- statement:
--   The Pi Tensor Commute construction uses the slice ML apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L178-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L178-L179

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

theorem GlobalTheory.PiTensorCommute.sliceML_apply (ψ : ∀ σ, Module.Dual ℂ (M σ)) (τ : ι) (t : ∀ σ, M σ) :
    sliceML ψ τ t = (∏ σ ∈ Finset.univ.erase τ, ψ σ (t σ)) • t τ := by sorry
