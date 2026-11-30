-- Prove2me | Theorems.hex_59.hex_40.Thm_LevelTowerAlt_Reg_usc_comp
-- name    : LevelTowerAlt.Reg.usc_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:26:57.457375+00:00
-- url     : https://prove2.me/theorems/59400dbb-e8b7-4007-960d-0bb171ef7fdb
-- title:
--   Reg: usc comp
-- statement:
--   The Reg construction uses the usc comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExpLeLogR.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExpLeLogR.lean#L14-L18

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_5c.hex_5f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExpLeLogR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm.A (IsPsh coordDiv)
open scoped ContDiff
open LevelTowerAlt LevelTowerAlt.Reg
variable {n : ℕ}

theorem LevelTowerAlt.Reg.usc_comp {U : Set (Fin n → ℂ)} {φ : (Fin n → ℂ) → ℝ} (h : UpperSemicontinuousOn φ U)
    {g : (Fin n → ℂ) → Fin n → ℂ} (hg : Continuous g) : UpperSemicontinuousOn (fun t => φ (g t)) (g ⁻¹' U) := by sorry
