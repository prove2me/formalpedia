-- Prove2me | Theorems.hex_89.hex_f1.Thm_GlobalTheory_CompanionTheory_InterpLoc_exists_finset_separating
-- name    : GlobalTheory.CompanionTheory.InterpLoc.exists_finset_separating
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:31.393645+00:00
-- url     : https://prove2.me/theorems/89f1cb94-9849-58b1-bcbe-b94846431d19
-- title:
--   Interp Loc: exists finset separating
-- statement:
--   The Interp Loc construction uses the exists finset separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterpolationLocalL2Bound.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterpolationLocalL2Bound.lean#L8-L36

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_5e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterpolationLocalL2Bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InterpLoc

theorem GlobalTheory.CompanionTheory.InterpLoc.exists_finset_separating {Y : Type} (Ψ : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ Ψ] :
    ∃ t : Finset Y, ∀ ψ ∈ Ψ, (∀ y ∈ t, ψ y = 0) → ψ = 0 := by sorry
