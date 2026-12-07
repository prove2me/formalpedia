-- Prove2me | Theorems.hex_b6.hex_50.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_outer_bound
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.outer_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:39.899739+00:00
-- url     : https://prove2.me/theorems/b65098c6-6950-5f91-ac38-912fbac94eba
-- title:
--   Damped Whittaker Gauge: outer bound
-- statement:
--   The Damped Whittaker Gauge construction uses the outer bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L89-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L89-L115

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.outer_bound (G : Fˣ → ℂ) {A N : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ h, G h ≠ 0 → A ≤ ord (h : F) ∧ ord (h : F) ≤ N) (hb : ∀ h, ‖G h‖ ≤ C) :
    ‖∫ h, G h ∂multHaar F‖ ≤ C * ((N - A + 1).toNat : ℝ) := by sorry
