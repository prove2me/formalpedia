-- Prove2me | Theorems.hex_64.hex_db.Thm_GlobalTheory_CompanionTheory_WaveSpd_IntDeriv_continuous_val_G
-- name    : GlobalTheory.CompanionTheory.WaveSpd.IntDeriv.continuous_val_G
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:04.102933+00:00
-- url     : https://prove2.me/theorems/64dbb99c-7e6c-594c-8e47-bd5309983d3b
-- title:
--   Int Deriv: continuous val G
-- statement:
--   The Int Deriv construction uses the continuous val G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivIntegralCompactSupport.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivIntegralCompactSupport.lean#L40-L40

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_06.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveSpd.IntDeriv.continuous_val_G : Continuous (fun y : G n => (y.val : Mat n)) := by sorry
