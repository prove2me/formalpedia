-- Prove2me | Theorems.hex_95.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_zero_case_cc5d80371234
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_zero_case_cc5d80371234
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:38.152135+00:00
-- url     : https://prove2.me/theorems/95dcf388-b1e7-57f3-8d37-bdf5c330e709
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle zero case cc5d80371234: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle zero case cc5d80371234
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle zero case cc5d80371234 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle zero case cc5d80371234 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L277-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L277-L287

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_zero_case_cc5d80371234 (A : FinHolAtlas 0 X) (Φ Ψ Θ : Fin 0 → LocPot X) {u v : X → ℝ}
    (cu : Continuous u) (cv : Continuous v) :
    mInt A Φ u - mInt A Ψ v = mInt A Θ (fun z => u z - v z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«zero_case» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_zero_case_cc5d80371234
