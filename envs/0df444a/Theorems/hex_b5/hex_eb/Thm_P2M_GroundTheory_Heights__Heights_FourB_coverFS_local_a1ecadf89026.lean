-- Prove2me | Theorems.hex_b5.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_local_a1ecadf89026
-- name    : P2M_GroundTheory_Heights__Heights_FourB_coverFS_local_a1ecadf89026
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:12:33.256053+00:00
-- url     : https://prove2.me/theorems/b5eb3d8a-b4b4-588f-b7a9-34947f251b6c
-- title:
--   P2 M Ground Theory Heights  Heights Four B cover FS local a1ecadf89026: P2 M Ground Theory Heights  Heights Four B cover FS local a1ecadf89026
-- statement:
--   The P2 M Ground Theory Heights  Heights Four B cover FS local a1ecadf89026 construction uses the P2 M Ground Theory Heights  Heights Four B cover FS local a1ecadf89026 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L29-L44

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_57.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsChartPartition
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyCoverMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FourB_coverFS_local_a1ecadf89026 {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
    {P : LocPot X} {q : X → Fin e → ℂ} {M₀ : Set X} {Δ : Set (Fin e → ℂ)} {d : ℕ}
    (hH : FubiniStudyCoverMass.Hyp A P q M₀ Δ d) (x : X) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) (hx : (A.chart j).symm y ∈ P.U x)
    (hm : (A.chart j).symm y ∈ M₀) :
    AnalyticAt ℂ (q ∘ (A.chart j).symm) y ∧ ∃ G : (Fin e → ℂ) → ℂ, AnalyticAt ℂ G y ∧
      P.φ x ∘ (A.chart j).symm =ᶠ[𝓝 y]
        fun y' => (coverFSPot e ∘ (q ∘ (A.chart j).symm)) y' + (G y').re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FourB».«coverFS_local» := P2M_GroundTheory_Heights__Heights_FourB_coverFS_local_a1ecadf89026
