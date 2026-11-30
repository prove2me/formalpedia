-- Prove2me | Theorems.hex_a5.hex_43.Thm_LevelTowerAlt_frequently_ne
-- name    : LevelTowerAlt.frequently_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:44:33.505873+00:00
-- url     : https://prove2.me/theorems/a54315ff-300c-554a-bb5e-24e5383a5179
-- title:
--   Level Tower Alt: frequently ne
-- statement:
--   The Level Tower Alt construction uses the frequently ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdEqZeroIffCoordDiv.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdEqZeroIffCoordDiv.lean#L12-L15

import Mathlib
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Definitions.hex_eb.hex_48.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdEqZeroIffCoordDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open scoped ContDiff
open ReciprocityTheory.AnForm.A (coordDiv)
open LevelTowerAlt
variable {n : ℕ}

theorem LevelTowerAlt.frequently_ne (c y : Fin n → ℂ) : ∃ᶠ y' in 𝓝 y, ∀ k, y' k ≠ c k := by sorry
