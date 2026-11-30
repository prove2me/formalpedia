-- Prove2me | Theorems.hex_d5.hex_d9.Thm_GlobalTheory_CompanionTheory_WaveK_Lin_wave_add
-- name    : GlobalTheory.CompanionTheory.WaveK.Lin.wave_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:27:59.925529+00:00
-- url     : https://prove2.me/theorems/d5d998ac-f14d-5706-8cc6-9668379ec477
-- title:
--   Lin: wave add
-- statement:
--   The Lin construction uses the wave add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivTwoSmul.lean#L131-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivTwoSmul.lean#L131-L142

import Mathlib
import Definitions.hex_1b.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjKInner
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Base
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Lin
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveK.Lin.wave_add {E : KMod n} {u v : ℝ → Mat n → E.V} (hu : IsWave E u) (hv : IsWave E v) :
    IsWave E fun t y => u t y + v t y := by sorry
