-- Prove2me | Theorems.hex_b1.hex_dd.Thm_LevelTowerAlt_eq_of_eventually_ne
-- name    : LevelTowerAlt.eq_of_eventually_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:24.490997+00:00
-- url     : https://prove2.me/theorems/b1dd2683-21a6-5985-b7a9-a73ad1d78961
-- title:
--   Level Tower Alt: eq of eventually ne
-- statement:
--   The Level Tower Alt construction uses the eq of eventually ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdEqZeroIffCoordDiv.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdEqZeroIffCoordDiv.lean#L17-L20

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

theorem LevelTowerAlt.eq_of_eventually_ne {β : Type*} [TopologicalSpace β] [T2Space β] {f g : (Fin n → ℂ) → β} (c : Fin n → ℂ)
    {y : Fin n → ℂ} (hf : ContinuousAt f y) (hg : ContinuousAt g y)
    (h : ∀ᶠ y' in 𝓝 y, (∀ k, y' k ≠ c k) → f y' = g y') : f y = g y := by sorry
