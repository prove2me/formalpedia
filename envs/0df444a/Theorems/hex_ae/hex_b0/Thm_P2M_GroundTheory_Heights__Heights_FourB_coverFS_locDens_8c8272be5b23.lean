-- Prove2me | Theorems.hex_ae.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_locDens_8c8272be5b23
-- name    : P2M_GroundTheory_Heights__Heights_FourB_coverFS_locDens_8c8272be5b23
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:01.46644+00:00
-- url     : https://prove2.me/theorems/aeb034ec-3fba-5b1a-b601-97f9190b8008
-- title:
--   P2 M Ground Theory Heights  Heights Four B cover FS loc Dens 8c8272be5b23: P2 M Ground Theory Heights  Heights Four B cover FS loc Dens 8c8272be5b23
-- statement:
--   The P2 M Ground Theory Heights  Heights Four B cover FS loc Dens 8c8272be5b23 construction uses the P2 M Ground Theory Heights  Heights Four B cover FS loc Dens 8c8272be5b23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L66-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L66-L86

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

theorem P2M_GroundTheory_Heights__Heights_FourB_coverFS_locDens_8c8272be5b23 (hFS : FubiniStudyChartDensity.Statement) {e : ℕ} {X : Type}
    [TopologicalSpace X] {A : FinHolAtlas e X} {P : LocPot X} {q : X → Fin e → ℂ} {M₀ : Set X}
    {Δ : Set (Fin e → ℂ)} {d : ℕ} (hH : FubiniStudyCoverMass.Hyp A P q M₀ Δ d) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hm : (A.chart j).symm y ∈ M₀) :
    locDens A (fun _ => P) j y =
      (e.factorial : ℝ) / (Real.pi ^ e * (1 + ∑ i, ‖q ((A.chart j).symm y) i‖ ^ 2) ^ (e + 1)) *
        ‖LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) y :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FourB».«coverFS_locDens» := P2M_GroundTheory_Heights__Heights_FourB_coverFS_locDens_8c8272be5b23
