-- Prove2me | Theorems.hex_85.hex_14.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_sub_left
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.herm_sub_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:28:18.763478+00:00
-- url     : https://prove2.me/theorems/85146e11-1719-59f7-ada4-6e29544f59bb
-- title:
--   Flag: herm sub left
-- statement:
--   The Flag construction uses the herm sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L32-L33

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_6d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_left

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

theorem GlobalTheory.CompanionTheory.KFin.Flag.herm_sub_left (H : IsHerm c h) (x y z : V) : h (x - y) z = h x z - h y z := by sorry
