-- Prove2me | Theorems.hex_50.hex_00.Thm_GlobalTheory_CompanionTheory_Kaehler_derivation_mem_span
-- name    : GlobalTheory.CompanionTheory.Kaehler.derivation_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:26.160796+00:00
-- url     : https://prove2.me/theorems/5000c17e-ffcf-4a9a-bc87-cc360584d5da
-- title:
--   Kaehler: derivation mem span
-- statement:
--   The Kaehler construction uses the derivation mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerDifferentialsSpanLocal.lean#L6-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerDifferentialsSpanLocal.lean#L6-L38

import Mathlib
import Definitions.hex_4d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerDifferentialsSpanLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Kaehler

theorem GlobalTheory.CompanionTheory.Kaehler.derivation_mem_span {S B M : Type} [CommRing S] [Algebra ℚ S] [CommRing B]
    [AddCommGroup M] [Module B M] (ψ : S →+* B) (D₀ : S →+ M)
    (leib : ∀ a b, D₀ (a * b) = ψ a • D₀ b + ψ b • D₀ a)
    {n : ℕ} (z : Fin n → S)
    (hz : Submodule.span S (Set.range fun i => KaehlerDifferential.D ℚ S (z i)) = ⊤) (s : S) :
    D₀ s ∈ Submodule.span B (Set.range fun i => D₀ (z i)) := by sorry
