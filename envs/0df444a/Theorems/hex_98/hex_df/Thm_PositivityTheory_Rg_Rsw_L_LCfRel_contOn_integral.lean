-- Prove2me | Theorems.hex_98.hex_df.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_contOn_integral
-- name    : PositivityTheory.Rg.Rsw.L.LCfRel.contOn_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:23.357471+00:00
-- url     : https://prove2.me/theorems/98dfe967-6b61-4ea2-b228-cd632817e3c8
-- title:
--   LCf Rel: cont On integral
-- statement:
--   The LCf Rel construction uses the cont On integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L36-L42

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem PositivityTheory.Rg.Rsw.L.LCfRel.contOn_integral (ν : Measure X) [IsFiniteMeasure ν] (F : ℂ → X → ℂ) {s : Set ℂ}
    (hF : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (s ×ˢ Set.univ)) {M : ℝ} (hM : ∀ z ∈ s, ∀ x, ‖F z x‖ ≤ M) :
    ContinuousOn (fun z => ∫ x, F z x ∂ν) s := by sorry
