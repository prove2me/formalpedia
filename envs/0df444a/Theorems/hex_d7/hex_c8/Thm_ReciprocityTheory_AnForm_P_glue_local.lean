-- Prove2me | Theorems.hex_d7.hex_c8.Thm_ReciprocityTheory_AnForm_P_glue_local
-- name    : ReciprocityTheory.AnForm.P.glue_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:41.97329+00:00
-- url     : https://prove2.me/theorems/d7c86ab7-0eb4-52a7-bf12-9de229faa748
-- title:
--   P: glue local
-- statement:
--   The P construction uses the glue local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegGlue.lean#L227-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegGlue.lean#L227-L287

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem ReciprocityTheory.AnForm.P.glue_local [T2Space X] (B : FinHolAtlas e X)
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) (f η : Fin B.n → X → ℝ)
    (δ Mb : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη0 : ∀ j, ∀ y ∈ chartBall B j 1, η j y = 0) (hη1 : ∀ j, ∀ y ∉ chartBall B j (9 / 8), η j y = -1)
    (hMb : ∀ j, ∀ y ∈ chartBall B j (5 / 4), |f j y| ≤ Mb)
    (hov : ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f j y - f k y| ≤ δ)
    (y₀ : X) (k₀ : Fin B.n) (hk₀ : y₀ ∈ chartBall B k₀ 1) :
    ∃ W : Set X, IsOpen W ∧ y₀ ∈ W ∧ W ⊆ chartBall B k₀ 1 ∧
      (∀ j, y₀ ∈ chartBall B j (5 / 4) → W ⊆ chartBall B j (5 / 4)) ∧
      ∀ j, y₀ ∉ chartBall B j (5 / 4) → ∀ y ∈ W,
        glueArg B f η δ Mb j y + δ ≤ glueArg B f η δ Mb k₀ y := by sorry
