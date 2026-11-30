-- Prove2me | Theorems.hex_a9.hex_1d.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_diffOn_integral
-- name    : PositivityTheory.Rg.Rsw.L.LCfRel.diffOn_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:07.87023+00:00
-- url     : https://prove2.me/theorems/a91dc152-89c0-46e8-85f0-2cb12d488e03
-- title:
--   LCf Rel: diff On integral
-- statement:
--   The LCf Rel construction uses the diff On integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L44-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L44-L80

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

theorem PositivityTheory.Rg.Rsw.L.LCfRel.diffOn_integral (ν : Measure X) [IsFiniteMeasure ν] (F : ℂ → X → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (U ×ˢ Set.univ)) (hd : ∀ x, DifferentiableOn ℂ (F · x) U)
    (hb : ∀ S ⊆ U, IsCompact S → ∃ M, ∀ z ∈ S, ∀ x, ‖F z x‖ ≤ M) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂ν) U := by sorry
