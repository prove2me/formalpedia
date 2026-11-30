-- Prove2me | Theorems.hex_4c.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_measurable_indicator_normSq
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.measurable_indicator_normSq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:59:05.489597+00:00
-- url     : https://prove2.me/theorems/4c1b2372-5766-5f23-847c-43d555d63075
-- title:
--   Fwd: measurable indicator norm Sq
-- statement:
--   The Fwd construction uses the measurable indicator norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L40-L53

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.measurable_indicator_normSq (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp]
    (W : Mat k r → Vp)
    (hW : ContinuousOn (fun y : Mt k r => W (Matrix.of y)) {y | Matrix.of y ∈ UH (Hpk k r)}) :
    Measurable (Set.indicator {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)}
      (fun y => (‖W (Matrix.of y)‖₊ : ℝ≥0∞) ^ 2)) := by sorry
