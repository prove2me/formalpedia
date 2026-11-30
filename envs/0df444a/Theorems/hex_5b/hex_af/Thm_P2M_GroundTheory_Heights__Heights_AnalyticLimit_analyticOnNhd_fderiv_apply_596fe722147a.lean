-- Prove2me | Theorems.hex_5b.hex_af.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_analyticOnNhd_fderiv_apply_596fe722147a
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_analyticOnNhd_fderiv_apply_596fe722147a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:17:37.993922+00:00
-- url     : https://prove2.me/theorems/5bafd6e4-d4f6-4be7-8fa9-6e1932f7a1b7
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit analytic On Nhd fderiv apply 596fe722147a: P2 M Ground Theory Heights  Heights Analytic Limit analytic On Nhd fderiv apply 596fe722147a
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit analytic On Nhd fderiv apply 596fe722147a construction uses the P2 M Ground Theory Heights  Heights Analytic Limit analytic On Nhd fderiv apply 596fe722147a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L72-L75

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric Set Filter Topology
open scoped Interval
noncomputable section
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_analyticOnNhd_fderiv_apply_596fe722147a {Ω : Set (Fin D → ℂ)} {F : (Fin D → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Ω)
    (v : Fin D → ℂ) : AnalyticOnNhd ℂ (fun w => fderiv ℂ F w v) Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«analyticOnNhd_fderiv_apply» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_analyticOnNhd_fderiv_apply_596fe722147a
