-- Prove2me | Theorems.hex_c3.hex_9e.Thm_ReciprocityTheory_AnForm_Osgood_norm_torusMap_sub
-- name    : ReciprocityTheory.AnForm.Osgood.norm_torusMap_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:18:26.202975+00:00
-- url     : https://prove2.me/theorems/c39edbad-839f-4918-a1db-b2217c1a0a50
-- title:
--   Osgood: norm torus Map sub
-- statement:
--   The Osgood construction uses the norm torus Map sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/AnalyticCharts/OsgoodA.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/AnalyticCharts/OsgoodA.lean#L37-L46

import Mathlib
import Definitions.hex_20.hex_b0.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_OsgoodA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.Osgood
open Complex Metric MeasureTheory Set Filter Topology
open scoped Real

theorem ReciprocityTheory.AnForm.Osgood.norm_torusMap_sub {n : ℕ} (c : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : Fin n → ℝ) (i : Fin n) :
    ‖torusMap c (fun _ => r) θ i - c i‖ = r := by sorry
