-- Prove2me | Theorems.hex_74.hex_17.Thm_GlobalTheory_CompanionTheory_KFin_Flag_exists_partner
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.exists_partner
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:23.50368+00:00
-- url     : https://prove2.me/theorems/7417e007-a187-5b10-8d6e-ef57d1064c07
-- title:
--   Flag: exists partner
-- statement:
--   The Flag construction uses the exists partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L172-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L172-L243

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.Flag.exists_partner (hR : IsHermRing c 𝔬) (H : IsHerm c h) {L : Submodule 𝔬 V}
    (hL : IsMaxEven c 𝔬 h L) {x₁ y₁ : V} (hxx : h x₁ x₁ = 0) (hxy : h x₁ y₁ = 1) :
    ∃ u : R, IsUnit u ∧ ∃ y ∈ L, u • x₁ ∈ L ∧ IsHyp h (u • x₁) y := by sorry
