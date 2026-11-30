-- Prove2me | Theorems.hex_7e.hex_a3.Thm_GlobalTheory_CompanionTheory_Ggeo_RegularDvd_exists_of_mem_map
-- name    : GlobalTheory.CompanionTheory.Ggeo.RegularDvd.exists_of_mem_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:58:02.652066+00:00
-- url     : https://prove2.me/theorems/7ea34094-36b4-5af1-bda2-7a186dd9b5d1
-- title:
--   Regular Dvd: exists of mem map
-- statement:
--   The Regular Dvd construction uses the exists of mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIdealExtensionLocalDomain.lean#L88-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIdealExtensionLocalDomain.lean#L88-L104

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

theorem GlobalTheory.CompanionTheory.Ggeo.RegularDvd.exists_of_mem_map {R B : Type} [CommRing R] [CommRing B] (u : R →+* B) (p : Ideal R)
    (hp : p.IsPrime) (π : R) (hloc : ∀ x ∈ p, ∃ s, s ∉ p ∧ ∃ z, s * x = π * z)
    (g : B) (hg : g ∈ p.map u) : ∃ t, t ∉ p ∧ ∃ h, u t * g = u π * h := by sorry
