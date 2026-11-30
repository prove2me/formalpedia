-- Prove2me | Theorems.hex_67.hex_6f.Thm_GlobalTheory_CompanionTheory_HilbMoll_opConv_mem_of_isClosed
-- name    : GlobalTheory.CompanionTheory.HilbMoll.opConv_mem_of_isClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:44:34.468507+00:00
-- url     : https://prove2.me/theorems/676f0acc-3dd8-5009-953a-52ae9ce4e8b3
-- title:
--   Hilb Moll: op Conv mem of is Closed
-- statement:
--   The Hilb Moll construction uses the op Conv mem of is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollifierApproximationHilbert.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollifierApproximationHilbert.lean#L12-L28

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_23.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollifierApproximationHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HilbMoll
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.HilbMoll.opConv_mem_of_isClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (α : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (W : Submodule ℂ H) (hWc : IsClosed (W : Set H)) (hWs : ∀ g ∈ UJset ε, ∀ x ∈ W, σ g x ∈ W)
    {x : H} (hx : x ∈ W) : opConv ε σ α x ∈ W := by sorry
