-- Prove2me | Theorems.hex_a5.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_locAt_mono
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:13:50.217847+00:00
-- url     : https://prove2.me/theorems/a50f2bfb-24e0-5d79-a7a7-352b91453ecd
-- title:
--   Loc Frame: loc At mono
-- statement:
--   The Loc Frame construction uses the loc At mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L18-L21

import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_mono {W : Type} [AddCommGroup W] [Module (𝓞 L) W] (v : FinitePlace L)
    {A B : Submodule (𝓞 L) W} (h : A ≤ B) : locAt v A ≤ locAt v B := by sorry
