-- Prove2me | Theorems.hex_95.hex_d8.Thm_GlobalTheory_CompanionTheory_SkewWords_sum_sq_eq
-- name    : GlobalTheory.CompanionTheory.SkewWords.sum_sq_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:19:30.88946+00:00
-- url     : https://prove2.me/theorems/95d8c069-6a08-59a3-a77f-a2925527495a
-- title:
--   Skew Words: sum sq eq
-- statement:
--   The Skew Words construction uses the sum sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L132-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L132-L140

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)

theorem GlobalTheory.CompanionTheory.SkewWords.sum_sq_eq (hs : ∀ i u v, ⟪X i u, v⟫_ℂ = -⟪u, X i v⟫_ℂ) (a : V) :
    ∑ i, ‖X i a‖ ^ 2 = (⟪a, lap X a⟫_ℂ).re := by sorry
