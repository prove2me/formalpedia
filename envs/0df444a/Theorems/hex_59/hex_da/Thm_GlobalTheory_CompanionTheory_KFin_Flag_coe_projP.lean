-- Prove2me | Theorems.hex_59.hex_da.Thm_GlobalTheory_CompanionTheory_KFin_Flag_coe_projP
-- name    : GlobalTheory.CompanionTheory.KFin.Flag.coe_projP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:27:14.16127+00:00
-- url     : https://prove2.me/theorems/59da95e5-c04b-5aa9-b8f5-c49c5485c7ba
-- title:
--   Flag: coe proj P
-- statement:
--   The Flag construction uses the coe proj P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L248-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBase.lean#L248-L249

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

theorem GlobalTheory.CompanionTheory.KFin.Flag.coe_projP (H : IsHerm c h) {x y : V} (hy : IsHyp h x y) (z : V) :
    (projP H hy z : V) = projV H x y z := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.KFin.Flag.coe_projP
