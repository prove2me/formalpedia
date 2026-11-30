-- Prove2me | Theorems.hex_ab.hex_64.Thm_GlobalTheory_CompanionTheory_WaveK_Uniq_Epow_smooth
-- name    : GlobalTheory.CompanionTheory.WaveK.Uniq.Epow_smooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:28:05.510078+00:00
-- url     : https://prove2.me/theorems/ab64c53a-4676-59b4-a251-42f880aee257
-- title:
--   Uniq: Epow smooth
-- statement:
--   The Uniq construction uses the Epow smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveUniqOfWaveSpeed.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveUniqOfWaveSpeed.lean#L25-L40

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_7e.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqOfWaveSpeed
import Theorems.hex_da.hex_b6.Thm_GlobalTheory_CompanionTheory_WaveAll_Epow_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Uniq
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveK.Uniq.Epow_smooth {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (s : Bool) (m : ℕ) :
    ∀ a b : Fin n, ContDiffOn ℝ ∞ (Epow s m a b f) (GLs n) := by sorry
