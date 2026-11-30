-- Prove2me | Theorems.hex_bf.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_locAt_locAt
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_locAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:14:04.401549+00:00
-- url     : https://prove2.me/theorems/bf566f5e-b301-54a1-aeb4-d0662e5d882e
-- title:
--   Loc Frame: loc At loc At
-- statement:
--   The Loc Frame construction uses the loc At loc At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L10-L16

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.locAt_locAt {W : Type} [AddCommGroup W] [Module (𝓞 L) W] (v : FinitePlace L)
    (A : Submodule (𝓞 L) W) : locAt v (locAt v A) = locAt v A := by sorry
