-- Prove2me | Theorems.hex_69.hex_95.Thm_GlobalTheory_CompanionTheory_Relay_ball_average_fibre_count
-- name    : GlobalTheory.CompanionTheory.Relay.ball_average_fibre_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:36:57.435392+00:00
-- url     : https://prove2.me/theorems/6995c9a4-2c37-5e24-8229-7decc657fbee
-- title:
--   Relay: ball average fibre count
-- statement:
--   The Relay construction uses the ball average fibre count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/BallAverageFibreCount.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/BallAverageFibreCount.lean#L11-L17

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_75.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibreCountRotationInvariantStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
import Definitions.hex_3a.hex_f5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TXgzChowMahlerE0reduce
import Definitions.hex_ff.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.ball_average_fibre_count : ∀ (n e : ℕ) (S : Set (EuclideanSpace ℂ (Fin n))), IsScaleStable S → IsSigmaCompact S →
  ∀ T : ℝ≥0∞ → ℝ≥0∞, Measurable T →
    ∫⁻ π : Fin (e + 1) → Fin n → ℂ, matGauss π *
        ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℂ (Fin (e + 1))) 1), T (cntOver S π w) =
      volume (Metric.ball (0 : EuclideanSpace ℂ (Fin (e + 1))) 1) *
        ∫⁻ π : Fin (e + 1) → Fin n → ℂ, matGauss π * T (cntOver S π (firstCoordVec (e + 1))) := by sorry
