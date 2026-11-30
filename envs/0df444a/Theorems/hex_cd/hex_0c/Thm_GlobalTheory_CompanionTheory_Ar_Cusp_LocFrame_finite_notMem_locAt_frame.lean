-- Prove2me | Theorems.hex_cd.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_finite_notMem_locAt_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.finite_notMem_locAt_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:52.665228+00:00
-- url     : https://prove2.me/theorems/cd0c7cf4-40d6-5ed4-aa63-f7b399c497e3
-- title:
--   Loc Frame: finite not Mem loc At frame
-- statement:
--   The Loc Frame construction uses the finite not Mem loc At frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L86-L94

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.finite_notMem_locAt_frame {T : FinitePlace L → Matrix (Fin n) (Fin n) L}
    (hfin : {v : FinitePlace L | ¬ UnitAt v (T v)}.Finite) (x : Fin n → L) :
    {w : FinitePlace L | x ∉ locAt w (frame (T w))}.Finite := by sorry
