-- Prove2me | Theorems.hex_87.hex_86.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_perp_right
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.herm_perp_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:27:48.266326+00:00
-- url     : https://prove2.me/theorems/8786c012-162f-5cb6-b9c2-9c3f9d065062
-- title:
--   Flag: herm perp right
-- statement:
--   The Flag construction uses the herm perp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L97-L103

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

theorem GlobalTheory.CompanionTheory.KFin.Flag.herm_perp_right (H : IsHerm c h) {x y z : V} (hz : z ∈ perp H x y) (w : V) :
    h z (projV H x y w) = h z w := by sorry
