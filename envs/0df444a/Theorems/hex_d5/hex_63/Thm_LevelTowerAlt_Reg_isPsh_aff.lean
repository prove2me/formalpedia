-- Prove2me | Theorems.hex_d5.hex_63.Thm_LevelTowerAlt_Reg_isPsh_aff
-- name    : LevelTowerAlt.Reg.isPsh_aff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:20:23.337031+00:00
-- url     : https://prove2.me/theorems/d563d570-67d7-40d9-be00-5448e8366893
-- title:
--   Reg: is Psh aff
-- statement:
--   The Reg construction uses the is Psh aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExpLeLogR.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExpLeLogR.lean#L20-L26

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

theorem LevelTowerAlt.Reg.isPsh_aff {U : Set (Fin n → ℂ)} {φ : (Fin n → ℂ) → ℝ} (h : IsPsh U φ) (t₀ : Fin n → ℂ) (c : ℂ) :
    IsPsh ((fun t => t₀ + c • t) ⁻¹' U) fun t => φ (t₀ + c • t) := by sorry
