-- Prove2me | Theorems.hex_6e.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_finite_not_le_one
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.finite_not_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:56.685764+00:00
-- url     : https://prove2.me/theorems/6efb7fa8-dea6-55e8-bc36-13a58b84958b
-- title:
--   Loc Frame: finite not le one
-- statement:
--   The Loc Frame construction uses the finite not le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L23-L31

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.finite_not_le_one (a : L) : {w : FinitePlace L | ¬ w a ≤ 1}.Finite := by sorry
