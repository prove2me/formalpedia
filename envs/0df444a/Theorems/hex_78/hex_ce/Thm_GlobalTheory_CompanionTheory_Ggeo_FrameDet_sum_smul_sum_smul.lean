-- Prove2me | Theorems.hex_78.hex_ce.Thm_GlobalTheory_CompanionTheory_Ggeo_FrameDet_sum_smul_sum_smul
-- name    : GlobalTheory.CompanionTheory.Ggeo.FrameDet.sum_smul_sum_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:17.839362+00:00
-- url     : https://prove2.me/theorems/78ce2fc9-deec-4a3e-aab5-28d929336d71
-- title:
--   Frame Det: sum smul sum smul
-- statement:
--   The Frame Det construction uses the sum smul sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MatrixEqOfLinearIndependent.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MatrixEqOfLinearIndependent.lean#L24-L28

import Mathlib
import Definitions.hex_b0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MatrixEqOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.FrameDet
open scoped BigOperators

theorem GlobalTheory.CompanionTheory.Ggeo.FrameDet.sum_smul_sum_smul {Ω M : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    {n : ℕ} (w : Fin n → M) (C D : Matrix (Fin n) (Fin n) Ω) (i : Fin n) :
    ∑ j, C i j • ∑ k, D j k • w k = ∑ k, (C * D) i k • w k := by sorry
