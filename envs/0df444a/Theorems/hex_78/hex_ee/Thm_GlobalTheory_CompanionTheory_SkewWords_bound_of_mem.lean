-- Prove2me | Theorems.hex_78.hex_ee.Thm_GlobalTheory_CompanionTheory_SkewWords_bound_of_mem
-- name    : GlobalTheory.CompanionTheory.SkewWords.bound_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:18:39.091973+00:00
-- url     : https://prove2.me/theorems/78eed2d7-4f92-5134-8b95-9f6a46bc7045
-- title:
--   Skew Words: bound of mem
-- statement:
--   The Skew Words construction uses the bound of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L53-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L53-L71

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

theorem GlobalTheory.CompanionTheory.SkewWords.bound_of_mem {m : ℕ} {T : Module.End ℂ V} (hT : T ∈ wspan X m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖T u‖ ≤ C * bsum X m u := by sorry
