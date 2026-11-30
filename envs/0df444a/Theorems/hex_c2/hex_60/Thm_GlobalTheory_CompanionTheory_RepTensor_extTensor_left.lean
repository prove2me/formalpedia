-- Prove2me | Theorems.hex_c2.hex_60.Thm_GlobalTheory_CompanionTheory_RepTensor_extTensor_left
-- name    : GlobalTheory.CompanionTheory.RepTensor.extTensor_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:48:51.921469+00:00
-- url     : https://prove2.me/theorems/c2600801-f125-58e6-9d20-ba4dc177f79b
-- title:
--   Rep Tensor: ext Tensor left
-- statement:
--   The Rep Tensor construction uses the ext Tensor left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L9-L12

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

theorem GlobalTheory.CompanionTheory.RepTensor.extTensor_left {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ H W) (k : G) :
    extTensor ρ σ (k, 1) = TensorProduct.map (ρ k) LinearMap.id := by sorry
