-- Prove2me | Theorems.hex_cc.hex_97.Thm_GlobalTheory_CompanionTheory_WaveSpd_Vanish_dens_continuousOn
-- name    : GlobalTheory.CompanionTheory.WaveSpd.Vanish.dens_continuousOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:33:09.129741+00:00
-- url     : https://prove2.me/theorems/cc973185-efb5-5d0d-9f42-cacef99e7ce0
-- title:
--   Vanish: dens continuous On
-- statement:
--   The Vanish construction uses the dens continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyIdentityOfLengthFunction.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyIdentityOfLengthFunction.lean#L27-L36

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_c7.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfDerivLeMul
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_68.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunctionStatement
import Definitions.hex_6f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyIdentityOfLengthFunction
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.Vanish
variable {n : ℕ} {W : Type} [NormedAddCommGroup W]

theorem GlobalTheory.CompanionTheory.WaveSpd.Vanish.dens_continuousOn [NormedSpace ℝ W] (u : ℝ → Mat n → W) (hu : Sm u) (s : ℝ) :
    ContinuousOn (dens u s) (GLs n) := by sorry
