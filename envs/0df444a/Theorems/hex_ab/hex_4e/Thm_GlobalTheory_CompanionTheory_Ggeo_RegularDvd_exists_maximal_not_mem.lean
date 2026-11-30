-- Prove2me | Theorems.hex_ab.hex_4e.Thm_GlobalTheory_CompanionTheory_Ggeo_RegularDvd_exists_maximal_not_mem
-- name    : GlobalTheory.CompanionTheory.Ggeo.RegularDvd.exists_maximal_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:58:13.716625+00:00
-- url     : https://prove2.me/theorems/ab4eec5f-6054-4dca-a2e2-3efacb8f3045
-- title:
--   Regular Dvd: exists maximal not mem
-- statement:
--   The Regular Dvd construction uses the exists maximal not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIdealExtensionLocalDomain.lean#L56-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIdealExtensionLocalDomain.lean#L56-L86

import Mathlib
import Definitions.hex_7b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIdealExtensionLocalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.RegularDvd

theorem GlobalTheory.CompanionTheory.Ggeo.RegularDvd.exists_maximal_not_mem {R B : Type} [CommRing R] [CommRing B] (u : R →+* B)
    (hft : u.FiniteType) (p : Ideal R) (hp : p.IsMaximal)
    (hprime : ∀ a b : B, a * b ∈ p.map u → a ∈ p.map u ∨ b ∈ p.map u)
    (g : B) (hg : g ∉ p.map u) : ∃ m : Ideal B, m.IsMaximal ∧ p.map u ≤ m ∧ g ∉ m := by sorry
