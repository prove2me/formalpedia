-- Prove2me | Theorems.hex_bd.hex_b8.Thm_GlobalTheory_CompanionTheory_RepTensor_extTensor_right
-- name    : GlobalTheory.CompanionTheory.RepTensor.extTensor_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:29:45.986154+00:00
-- url     : https://prove2.me/theorems/bdb8d5d2-8ca9-5d0b-af4c-82592df52dba
-- title:
--   Rep Tensor: ext Tensor right
-- statement:
--   The Rep Tensor construction uses the ext Tensor right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L14-L17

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

theorem GlobalTheory.CompanionTheory.RepTensor.extTensor_right {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ H W) (h : H) :
    extTensor ρ σ (1, h) = TensorProduct.map LinearMap.id (σ h) := by sorry
