-- Prove2me | Theorems.hex_80.hex_94.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_contDiffAt_47897cdc341e
-- name    : P2M_GroundTheory_Heights__Heights_FourB_coverFS_contDiffAt_47897cdc341e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:12:33.453314+00:00
-- url     : https://prove2.me/theorems/8094ca6f-1f48-50ce-9168-484c69b6fafe
-- title:
--   P2 M Ground Theory Heights  Heights Four B cover FS cont Diff At 47897cdc341e: P2 M Ground Theory Heights  Heights Four B cover FS cont Diff At 47897cdc341e
-- statement:
--   The P2 M Ground Theory Heights  Heights Four B cover FS cont Diff At 47897cdc341e construction uses the P2 M Ground Theory Heights  Heights Four B cover FS cont Diff At 47897cdc341e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L46-L48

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

theorem P2M_GroundTheory_Heights__Heights_FourB_coverFS_contDiffAt_47897cdc341e {e : ℕ} {τ : (Fin e → ℂ) → (Fin e → ℂ)} {y : Fin e → ℂ}
    (hτ : AnalyticAt ℂ τ y) : ContDiffAt ℝ 2 (coverFSPot e ∘ τ) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FourB».«coverFS_contDiffAt» := P2M_GroundTheory_Heights__Heights_FourB_coverFS_contDiffAt_47897cdc341e
