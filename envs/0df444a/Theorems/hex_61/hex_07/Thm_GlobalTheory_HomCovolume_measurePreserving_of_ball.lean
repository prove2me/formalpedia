-- Prove2me | Theorems.hex_61.hex_07.Thm_GlobalTheory_HomCovolume_measurePreserving_of_ball
-- name    : GlobalTheory.HomCovolume.measurePreserving_of_ball
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:23:50.328788+00:00
-- url     : https://prove2.me/theorems/61078c48-afb9-4aef-82c2-f5d7d83c4091
-- title:
--   Hom Covolume: measure Preserving of ball
-- statement:
--   The Hom Covolume construction uses the measure Preserving of ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L59-L82

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem GlobalTheory.HomCovolume.measurePreserving_of_ball (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure W)
    [ν.IsAddHaarMeasure] (e : V ≃L[ℝ] W) (h : ∀ x, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1)
    (hv : μ (Metric.closedBall 0 1) = ν (Metric.closedBall 0 1)) : MeasurePreserving e μ ν := by sorry
