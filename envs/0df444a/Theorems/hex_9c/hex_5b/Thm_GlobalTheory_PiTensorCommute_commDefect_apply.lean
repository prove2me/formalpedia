-- Prove2me | Theorems.hex_9c.hex_5b.Thm_GlobalTheory_PiTensorCommute_commDefect_apply
-- name    : GlobalTheory.PiTensorCommute.commDefect_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:23:10.540647+00:00
-- url     : https://prove2.me/theorems/9c5bd237-748e-58eb-a7a5-68320b88eeab
-- title:
--   Pi Tensor Commute: comm Defect apply
-- statement:
--   The Pi Tensor Commute construction uses the comm Defect apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L130-L131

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

theorem GlobalTheory.PiTensorCommute.commDefect_apply {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (p : (X →ₗ[ℂ] X) × (Y →ₗ[ℂ] Y)) (t : X →ₗ[ℂ] Y) : commDefect p t = t ∘ₗ p.1 - p.2 ∘ₗ t := by sorry
