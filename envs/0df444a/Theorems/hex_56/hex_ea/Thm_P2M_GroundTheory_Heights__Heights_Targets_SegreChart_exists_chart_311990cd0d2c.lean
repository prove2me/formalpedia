-- Prove2me | Theorems.hex_56.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreChart_exists_chart_311990cd0d2c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_SegreChart_exists_chart_311990cd0d2c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:00:40.860518+00:00
-- url     : https://prove2.me/theorems/56ea5e53-86e0-594d-8a0f-303258d89b7e
-- title:
--   P2 M Ground Theory Heights  Heights Targets Segre Chart exists chart 311990cd0d2c: P2 M Ground Theory Heights  Heights Targets Segre Chart exists chart 311990cd0d2c
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Segre Chart exists chart 311990cd0d2c construction uses the P2 M Ground Theory Heights  Heights Targets Segre Chart exists chart 311990cd0d2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L67-L74

import Mathlib
import Definitions.hex_7b.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveClosedPointChart
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_69.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_exists_chart_da5014d82c1f
import Theorems.hex_a7.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Targets_exists_chart_69e894168a06
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e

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
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.SegreChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_SegreChart_exists_chart_311990cd0d2c {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) :
    ∃ f : ∀ k, ι k, ∀ k, y ⟨k, f k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«SegreChart».«exists_chart» := P2M_GroundTheory_Heights__Heights_Targets_SegreChart_exists_chart_311990cd0d2c
