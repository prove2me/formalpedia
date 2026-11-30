-- Prove2me | Theorems.hex_6b.hex_2b.Thm_GlobalTheory_CompanionTheory_FriedrichsFc_norm_map_le
-- name    : GlobalTheory.CompanionTheory.FriedrichsFc.norm_map_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:51.450384+00:00
-- url     : https://prove2.me/theorems/6b2bd1b7-41e3-5e50-b471-1adcb33b71f7
-- title:
--   Friedrichs Fc: norm map le
-- statement:
--   The Friedrichs Fc construction uses the norm map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FriedrichsExtensionFacts.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FriedrichsExtensionFacts.lean#L27-L41

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_99.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FriedrichsExtensionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FriedrichsFc
open UniformSpace (Completion)

theorem GlobalTheory.CompanionTheory.FriedrichsFc.norm_map_le {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ι B : E →ₗ[ℂ] H) (hB : ∀ u v, ⟪B u, ι v⟫_ℂ = ⟪u, v⟫_ℂ)
    (V V' : H →L[ℂ] H) (V₀ : E →ₗ[ℂ] E) (h1 : V' * V = 1)
    (hadj : ∀ u v, ⟪V u, v⟫_ℂ = ⟪u, V' v⟫_ℂ)
    (hι : ∀ u, V (ι u) = ι (V₀ u)) (hBV : ∀ u, B (V₀ u) = V (B u)) (u : E) :
    ‖V₀ u‖ ≤ ‖u‖ := by sorry
