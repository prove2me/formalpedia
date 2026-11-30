-- Prove2me | Theorems.hex_59.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_l2NormSq_of_chart_58f31eb4d1d3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_l2NormSq_of_chart_58f31eb4d1d3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:53.813457+00:00
-- url     : https://prove2.me/theorems/59b0f160-c224-5e1f-b665-27bf7d6111f2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel le l2 Norm Sq of chart 58f31eb4d1d3: P2 M Ground Theory Heights  Heights Hilbert Samuel le l2 Norm Sq of chart 58f31eb4d1d3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel le l2 Norm Sq of chart 58f31eb4d1d3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel le l2 Norm Sq of chart 58f31eb4d1d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnifBergmanLocal.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnifBergmanLocal.lean#L14-L47

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnifBergmanLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_l2NormSq_of_chart_58f31eb4d1d3 [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (W : Weight L)
    (dV : SmoothVolume A) {n : ℕ} {s : Fin A.n → X → ℂ} (hs : s ∈ L.sections n) (j : Fin A.n)
    {B : Set (Fin D → ℂ)} (hB : MeasurableSet B) (hBt : B ⊆ (A.chart j).target) {c : ℝ}
    (hc : 0 ≤ c) (hdens : ∀ y ∈ B, c ≤ dV.dens j y) :
    c * ∫ y in B, ‖s j ((A.chart j).symm y)‖ ^ 2 *
        Real.exp (-(n : ℝ) * W.φ j ((A.chart j).symm y)) ≤ sectionL2NormSq W dV n s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«le_l2NormSq_of_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_l2NormSq_of_chart_58f31eb4d1d3
