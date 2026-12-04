-- Prove2me | Theorems.hex_d8.hex_b6.Thm_GlobalTheory_CompanionTheory_KFin_Flag_isHerm_resForm
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.isHerm_resForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:10.695362+00:00
-- url     : https://prove2.me/theorems/d8b68f59-1c2c-5c3d-b8b5-37b54cf4bab6
-- title:
--   Flag: is Herm res Form
-- statement:
--   The Flag construction uses the is Herm res Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L62-L65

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

theorem GlobalTheory.CompanionTheory.KFin.Flag.isHerm_resForm (H : IsHerm c h) (W : Submodule R V) : IsHerm c (resForm h W) := by sorry
