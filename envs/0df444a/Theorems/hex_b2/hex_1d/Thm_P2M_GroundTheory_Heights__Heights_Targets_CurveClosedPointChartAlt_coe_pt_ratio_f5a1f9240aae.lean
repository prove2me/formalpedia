-- Prove2me | Theorems.hex_b2.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_ratio_f5a1f9240aae
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_ratio_f5a1f9240aae
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:40.598713+00:00
-- url     : https://prove2.me/theorems/b21d7f66-f5c0-5003-8820-ec5aaa6d5ca0
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt ratio f5a1f9240aae: P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt ratio f5a1f9240aae
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt ratio f5a1f9240aae construction uses the P2 M Ground Theory Heights  Heights Targets Curve Closed Point Chart Alt coe pt ratio f5a1f9240aae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveClosedPointChart.lean#L48-L52

import Mathlib
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
import Definitions.hex_3c.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointChart
import Definitions.hex_14.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointUnitSection
import Definitions.hex_81.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveClosedPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveClosedPointChartAlt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω] (y : (Σ k, ι k) → Ω) (f : ∀ k, ι k)
variable {y f}

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_ratio_f5a1f9240aae (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) (g h : ∀ k, ι k) :
    ((pt y f ⟨(), h⟩ / pt y f ⟨(), g⟩ : fld y f) : Ω) =
      SegreChart.segre y ⟨(), h⟩ / SegreChart.segre y ⟨(), g⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveClosedPointChartAlt».«coe_pt_ratio» := P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_coe_pt_ratio_f5a1f9240aae
