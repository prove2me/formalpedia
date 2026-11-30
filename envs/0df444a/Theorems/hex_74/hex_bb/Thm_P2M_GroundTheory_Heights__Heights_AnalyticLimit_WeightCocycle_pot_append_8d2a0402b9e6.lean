-- Prove2me | Theorems.hex_74.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_append_8d2a0402b9e6
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_append_8d2a0402b9e6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:00.60232+00:00
-- url     : https://prove2.me/theorems/74bbaa21-6bbd-5109-8d70-725b4a447f6e
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot append 8d2a0402b9e6: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot append 8d2a0402b9e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot append 8d2a0402b9e6 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot append 8d2a0402b9e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L82-L84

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_append_8d2a0402b9e6 {d : ℕ} (A : FinHolAtlas d X) {L L' : List (LocPot X)}
    (h : ∀ x ∈ L, IsPotential A x) (h' : ∀ x ∈ L', IsPotential A x) :
    ∀ x ∈ L ++ L', IsPotential A x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«pot_append» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_append_8d2a0402b9e6
