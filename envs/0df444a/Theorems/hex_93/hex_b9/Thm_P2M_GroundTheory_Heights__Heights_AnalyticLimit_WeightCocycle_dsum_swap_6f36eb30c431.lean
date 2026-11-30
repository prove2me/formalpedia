-- Prove2me | Theorems.hex_93.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_dsum_swap_6f36eb30c431
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_dsum_swap_6f36eb30c431
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:36.457513+00:00
-- url     : https://prove2.me/theorems/93b91342-f755-5b3c-ab3b-5bb5081857b6
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle dsum swap 6f36eb30c431: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle dsum swap 6f36eb30c431
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle dsum swap 6f36eb30c431 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle dsum swap 6f36eb30c431 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L179-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L179-L193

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_dsum_swap_6f36eb30c431 (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k), f k j =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k), f j k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«dsum_swap» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_dsum_swap_6f36eb30c431
