-- Prove2me | Theorems.hex_a2.hex_46.Thm_GlobalTheory_CompanionTheory_TensorRank_rank_piTensorProduct_le_one
-- name    : GlobalTheory.CompanionTheory.TensorRank.rank_piTensorProduct_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:15.57631+00:00
-- url     : https://prove2.me/theorems/a246b55d-0cd2-55d9-99c6-cca0e3230f32
-- title:
--   Tensor Rank: rank pi Tensor Product le one
-- statement:
--   The Tensor Rank construction uses the rank pi Tensor Product le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorProductRankLeOne.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorProductRankLeOne.lean#L8-L21

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_86.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductRankLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorRank

theorem GlobalTheory.CompanionTheory.TensorRank.rank_piTensorProduct_le_one {α : Type} [Fintype α] (M : α → Type)
    [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (h : ∀ a, Module.rank ℂ (M a) ≤ 1) : Module.rank ℂ (⨂[ℂ] a, M a) ≤ 1 := by sorry
