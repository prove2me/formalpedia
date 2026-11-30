-- Prove2me | Theorems.hex_a8.hex_f5.Thm_GlobalTheory_CircleArc_measure_arc
-- name    : GlobalTheory.CircleArc.measure_arc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:44:10.461139+00:00
-- url     : https://prove2.me/theorems/a8f53c81-4760-52bf-84d8-f4d0a43a822f
-- title:
--   Circle Arc: measure arc
-- statement:
--   The Circle Arc construction uses the measure arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArc.lean#L54-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArc.lean#L54-L101

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal
noncomputable section
open GlobalTheory GlobalTheory.CircleArc
attribute [local instance] GlobalTheory.CircleArc.factTwoPiPos

theorem GlobalTheory.CircleArc.measure_arc : ∀ (τ : Measure ℂ) (ρ : ℝ), τ Set.univ < ⊤ → τ {z | ‖z‖ ≠ 1} = 0 →
    (∀ u : ℂ, ‖u‖ = 1 → τ.map (fun z => u * z) = τ) → 0 < ρ → ρ ≤ Real.pi →
    τ ((fun θ : ℝ => Complex.exp (θ * Complex.I)) '' Metric.ball 0 ρ) =
      τ Set.univ * ENNReal.ofReal (ρ / Real.pi) := by sorry
