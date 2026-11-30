-- Prove2me | Theorems.hex_81.hex_cb.Thm_GlobalTheory_CompanionTheory_RepTensor_contr_right
-- name    : GlobalTheory.CompanionTheory.RepTensor.contr_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:29:29.659357+00:00
-- url     : https://prove2.me/theorems/81cb8e78-4812-58f6-b1a6-f7517dfde593
-- title:
--   Rep Tensor: contr right
-- statement:
--   The Rep Tensor construction uses the contr right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L28-L35

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepTensor

theorem GlobalTheory.CompanionTheory.RepTensor.contr_right {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (B : Module.End ℂ W) (l : Module.Dual ℂ V) (v : V ⊗[ℂ] W) :
    B (TensorProduct.lid ℂ W (LinearMap.rTensor W l v)) =
      TensorProduct.lid ℂ W (LinearMap.rTensor W l (TensorProduct.map LinearMap.id B v)) := by sorry
