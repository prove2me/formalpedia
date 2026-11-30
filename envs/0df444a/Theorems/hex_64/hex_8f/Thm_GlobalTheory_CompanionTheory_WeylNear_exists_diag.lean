-- Prove2me | Theorems.hex_64.hex_8f.Thm_GlobalTheory_CompanionTheory_WeylNear_exists_diag
-- name    : GlobalTheory.CompanionTheory.WeylNear.exists_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:52:16.834+00:00
-- url     : https://prove2.me/theorems/648ffc5f-7152-585c-9dbc-35d15203a511
-- title:
--   Weyl Near: exists diag
-- statement:
--   The Weyl Near construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOfNearOfCharpolyEq.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOfNearOfCharpolyEq.lean#L8-L53

import Mathlib
import Definitions.hex_12.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOfNearOfCharpolyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeylNear

theorem GlobalTheory.CompanionTheory.WeylNear.exists_diag (n : ℕ) (s : Matrix (Fin n) (Fin n) ℂ) (hs : s.charpoly.Separable) :
    ∃ (P Q : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ), Function.Injective l ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * s * P = diagonal l := by sorry
