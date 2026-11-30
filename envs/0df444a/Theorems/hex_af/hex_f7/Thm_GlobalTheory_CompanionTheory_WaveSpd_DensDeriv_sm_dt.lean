-- Prove2me | Theorems.hex_af.hex_f7.Thm_GlobalTheory_CompanionTheory_WaveSpd_DensDeriv_sm_dt
-- name    : GlobalTheory.CompanionTheory.WaveSpd.DensDeriv.sm_dt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:43:41.556353+00:00
-- url     : https://prove2.me/theorems/aff7af4d-f9b5-441d-b489-7e94e6995328
-- title:
--   Dens Deriv: sm dt
-- statement:
--   The Dens Deriv construction uses the sm dt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityTimeDerivative.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityTimeDerivative.lean#L120-L121

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_c7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivative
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.DensDeriv
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem GlobalTheory.CompanionTheory.WaveSpd.DensDeriv.sm_dt {u : ℝ → Mat n → W} (hu : Sm u) : Sm (dt u) := by sorry
