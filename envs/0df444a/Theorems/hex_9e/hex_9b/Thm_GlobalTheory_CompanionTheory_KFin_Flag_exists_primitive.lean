-- Prove2me | Theorems.hex_9e.hex_9b.Thm_GlobalTheory_CompanionTheory_KFin_Flag_exists_primitive
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.exists_primitive
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:16.80121+00:00
-- url     : https://prove2.me/theorems/9e9bf031-9716-5806-ae3d-2e04705ed302
-- title:
--   Flag: exists primitive
-- statement:
--   The Flag construction uses the exists primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L146-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L146-L170

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_91.hex_5e.Thm_GlobalTheory_BadShare_exists_primitive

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

theorem GlobalTheory.CompanionTheory.KFin.Flag.exists_primitive (hR : IsHermRing c 𝔬) (H : IsHerm c h) {L : Submodule 𝔬 V}
    (hL : IsLat 𝔬 L) {x₁ y₁ : V} (hxy : h x₁ y₁ = 1) :
    ∃ u : R, IsUnit u ∧ u • x₁ ∈ L ∧ ∀ a : R, a • (u • x₁) ∈ L → a ∈ 𝔬 := by sorry
