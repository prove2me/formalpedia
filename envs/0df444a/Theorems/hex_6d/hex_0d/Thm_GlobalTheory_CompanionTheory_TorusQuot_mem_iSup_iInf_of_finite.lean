-- Prove2me | Theorems.hex_6d.hex_0d.Thm_GlobalTheory_CompanionTheory_TorusQuot_mem_iSup_iInf_of_finite
-- name    : GlobalTheory.CompanionTheory.TorusQuot.mem_iSup_iInf_of_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:38:30.321702+00:00
-- url     : https://prove2.me/theorems/6d0d5cd7-b748-5d41-9aaf-61d2b552b6fe
-- title:
--   Torus Quot: mem i Sup i Inf of finite
-- statement:
--   The Torus Quot construction uses the mem i Sup i Inf of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedEigenvectorExists.lean#L112-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedEigenvectorExists.lean#L112-L142

import Mathlib
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_60.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedEigenvectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusQuot
open Module Polynomial

theorem GlobalTheory.CompanionTheory.TorusQuot.mem_iSup_iInf_of_finite {Λ M : Type} [Group Λ] [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ Λ M) (hc : ∀ l l', ρ l * ρ l' = ρ l' * ρ l)
    (E : Submodule ℂ M) [FiniteDimensional ℂ E] (hE : ∀ l, ∀ x ∈ E, ρ l x ∈ E) (w : M)
    (hw : w ∈ E) :
    w ∈ ⨆ χ : Λ → ℂ, ⨅ l, End.maxGenEigenspace (ρ l : End ℂ M) (χ l) := by sorry
