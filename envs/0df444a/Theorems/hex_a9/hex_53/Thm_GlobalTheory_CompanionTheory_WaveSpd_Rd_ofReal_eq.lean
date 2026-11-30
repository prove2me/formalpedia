-- Prove2me | Theorems.hex_a9.hex_53.Thm_GlobalTheory_CompanionTheory_WaveSpd_Rd_ofReal_eq
-- name    : GlobalTheory.CompanionTheory.WaveSpd.Rd_ofReal_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:47:18.908688+00:00
-- url     : https://prove2.me/theorems/a95352b3-5bc7-5c6b-aee3-58136f6554c6
-- title:
--   Wave Spd: Rd of Real eq
-- statement:
--   The Wave Spd construction uses the Rd of Real eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRrEqZero.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRrEqZero.lean#L13-L21

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd

theorem GlobalTheory.CompanionTheory.WaveSpd.Rd_ofReal_eq {n : ℕ} {Ψ : Mat n → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ (GLs n)) (X : Mat n)
    {y : Mat n} (hy : y ∈ GLs n) :
    Rd X (fun z => (Ψ z : ℂ)) y = ((Rr X Ψ y : ℝ) : ℂ) := by sorry
