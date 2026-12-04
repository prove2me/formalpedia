-- Prove2me | Theorems.hex_92.hex_1e.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_perp_left
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.herm_perp_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:25.484237+00:00
-- url     : https://prove2.me/theorems/921e3a9c-a9c7-5366-9ee2-e9c0c87590a1
-- title:
--   Flag: herm perp left
-- statement:
--   The Flag construction uses the herm perp left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L90-L95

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
variable {R : Type} [CommRing R] {c : R →+* R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.Flag.herm_perp_left (H : IsHerm c h) {x y z : V} (hz : z ∈ perp H x y) (w : V) :
    h (projV H x y w) z = h w z := by sorry
