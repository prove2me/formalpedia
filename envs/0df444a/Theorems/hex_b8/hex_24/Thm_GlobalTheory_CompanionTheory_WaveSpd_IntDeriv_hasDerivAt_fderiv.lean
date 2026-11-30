-- Prove2me | Theorems.hex_b8.hex_24.Thm_GlobalTheory_CompanionTheory_WaveSpd_IntDeriv_hasDerivAt_fderiv
-- name    : GlobalTheory.CompanionTheory.WaveSpd.IntDeriv.hasDerivAt_fderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:55.295047+00:00
-- url     : https://prove2.me/theorems/b8245f95-9204-5705-81f5-679d327a49e7
-- title:
--   Int Deriv: has Deriv At fderiv
-- statement:
--   The Int Deriv construction uses the has Deriv At fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivIntegralCompactSupport.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivIntegralCompactSupport.lean#L12-L21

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

theorem GlobalTheory.CompanionTheory.WaveSpd.IntDeriv.hasDerivAt_fderiv {ρ : ℝ → Mat n → ℝ} (h : Sm ρ) (s : ℝ) {y : Mat n} (hy : y ∈ GLs n) :
    HasDerivAt (fun r => ρ r y) (fderiv ℝ (Function.uncurry ρ) (s, y) (1, 0)) s := by sorry
