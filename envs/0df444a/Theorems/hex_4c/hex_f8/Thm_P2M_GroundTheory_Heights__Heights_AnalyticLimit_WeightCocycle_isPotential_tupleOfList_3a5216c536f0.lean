-- Prove2me | Theorems.hex_4c.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_isPotential_tupleOfList_3a5216c536f0
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_isPotential_tupleOfList_3a5216c536f0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:09:24.694621+00:00
-- url     : https://prove2.me/theorems/4cf8c8cc-4448-5e87-ad68-729198a5b3cb
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle is Potential tuple Of List 3a5216c536f0: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle is Potential tuple Of List
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle is Potential tuple Of List 3a5216c536f0 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle is Potential tuple Of List 3a5216c536f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L71-L77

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_isPotential_tupleOfList_3a5216c536f0 {d : ℕ} (A : FinHolAtlas d X) {n : ℕ} {L : List (LocPot X)}
    (hL : ∀ x ∈ L, IsPotential A x) (i : Fin n) : IsPotential A (tupleOfList n L i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«isPotential_tupleOfList» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_isPotential_tupleOfList_3a5216c536f0
