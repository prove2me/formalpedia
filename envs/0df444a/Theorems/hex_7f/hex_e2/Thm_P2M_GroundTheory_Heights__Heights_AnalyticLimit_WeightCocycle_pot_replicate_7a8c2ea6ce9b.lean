-- Prove2me | Theorems.hex_7f.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_replicate_7a8c2ea6ce9b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_replicate_7a8c2ea6ce9b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:02.110118+00:00
-- url     : https://prove2.me/theorems/7fe23a9e-8376-5973-b1da-41596b798d06
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot replicate 7a8c2ea6ce9b: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot replicate 7a8c2ea6ce9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot replicate 7a8c2ea6ce9b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle pot replicate 7a8c2ea6ce9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L79-L80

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_replicate_7a8c2ea6ce9b {d : ℕ} (A : FinHolAtlas d X) {P : LocPot X} (hP : IsPotential A P) (k : ℕ) :
    ∀ x ∈ List.replicate k P, IsPotential A x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«pot_replicate» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_replicate_7a8c2ea6ce9b
