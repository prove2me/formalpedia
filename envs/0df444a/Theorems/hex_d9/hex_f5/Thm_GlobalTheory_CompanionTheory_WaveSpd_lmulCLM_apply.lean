-- Prove2me | Theorems.hex_d9.hex_f5.Thm_GlobalTheory_CompanionTheory_WaveSpd_lmulCLM_apply
-- name    : GlobalTheory.CompanionTheory.WaveSpd.lmulCLM_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:02.283869+00:00
-- url     : https://prove2.me/theorems/d9f504a1-e0ff-5411-928b-b03ab1043f63
-- title:
--   Wave Spd: lmul CLM apply
-- statement:
--   The Wave Spd construction uses the lmul CLM apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TranslatedLengthBoundedDerivative.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TranslatedLengthBoundedDerivative.lean#L23-L23

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_84.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveSpd.lmulCLM_apply (a y : Mat n) : lmulCLM a y = a * y := by sorry
