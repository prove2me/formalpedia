-- Prove2me | Theorems.hex_8a.hex_9d.Thm_GlobalTheory_CompanionTheory_KFin_Flag_mem_iff_of_hyp
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.mem_iff_of_hyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:47.913193+00:00
-- url     : https://prove2.me/theorems/8a9d481d-4658-5bce-af05-044204a85554
-- title:
--   Flag: mem iff of hyp
-- statement:
--   The Flag construction uses the mem iff of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L434-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L434-L448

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

theorem GlobalTheory.CompanionTheory.KFin.Flag.mem_iff_of_hyp (H : IsHerm c h) {x y : V} {L : Submodule 𝔬 V} (hE : IsEvenInt c 𝔬 h L)
    (hx : x ∈ L) (hy : y ∈ L) (z : V) :
    z ∈ L ↔ h y z ∈ 𝔬 ∧ h x z ∈ 𝔬 ∧ projV H x y z ∈ L := by sorry
