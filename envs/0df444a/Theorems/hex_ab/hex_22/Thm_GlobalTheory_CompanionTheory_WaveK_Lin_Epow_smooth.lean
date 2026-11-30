-- Prove2me | Theorems.hex_ab.hex_22.Thm_GlobalTheory_CompanionTheory_WaveK_Lin_Epow_smooth
-- name    : GlobalTheory.CompanionTheory.WaveK.Lin.Epow_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:23:06.085184+00:00
-- url     : https://prove2.me/theorems/ab22a66e-b6e6-55e2-9910-1e7a6d61974b
-- title:
--   Lin: Epow smooth
-- statement:
--   The Lin construction uses the Epow smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivTwoSmul.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivTwoSmul.lean#L29-L44

import Mathlib
import Definitions.hex_1b.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjKInner
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoSmul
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
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Base
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Lin
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveK.Lin.Epow_smooth {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (s : Bool) (m : ℕ) :
    ∀ a b : Fin n, ContDiffOn ℝ ∞ (Epow s m a b f) (GLs n) := by sorry
