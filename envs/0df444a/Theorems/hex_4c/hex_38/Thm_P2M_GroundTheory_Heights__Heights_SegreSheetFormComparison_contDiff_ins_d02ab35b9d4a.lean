-- Prove2me | Theorems.hex_4c.hex_38.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_ins_d02ab35b9d4a
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_ins_d02ab35b9d4a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:52.8574+00:00
-- url     : https://prove2.me/theorems/4c38da61-3e8f-510c-b242-551d32316b5e
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison cont Diff ins d02ab35b9d4a: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison cont Diff ins d02ab35b9d4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison cont Diff ins d02ab35b9d4a construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison cont Diff ins d02ab35b9d4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L117-L125

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_ins_d02ab35b9d4a : ContDiff ℝ ∞ (ins jj) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«contDiff_ins» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_ins_d02ab35b9d4a
