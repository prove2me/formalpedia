-- Prove2me | Theorems.hex_c6.hex_cc.Thm_GlobalTheory_exists_root_of_unity_close_of_pow_close
-- name    : GlobalTheory.exists_root_of_unity_close_of_pow_close
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:23.456804+00:00
-- url     : https://prove2.me/theorems/c6cc1dd7-fe83-4172-8431-c2de213e68b7
-- title:
--   Global Theory: exists root of unity close of pow close
-- statement:
--   The Global Theory construction uses the exists root of unity close of pow close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRootOfUnityCloseOfPowReducesOne.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRootOfUnityCloseOfPowReducesOne.lean#L10-L31

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_71.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootOfUnityCloseOfPowReducesOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory
open Polynomial

theorem GlobalTheory.exists_root_of_unity_close_of_pow_close : ∀ {Ω K : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field K]
    [Algebra Ω K] (W : ValuationSubring K) (x : K) (N : ℕ), 0 < N → W.valuation (x ^ N - 1) < 1 →
    ∃ ζ : Ω, ζ ^ N = 1 ∧ W.valuation (x - algebraMap Ω K ζ) < 1 := by sorry
