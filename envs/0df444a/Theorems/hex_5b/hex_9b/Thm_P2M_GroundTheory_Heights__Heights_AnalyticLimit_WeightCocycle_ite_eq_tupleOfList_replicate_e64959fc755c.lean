-- Prove2me | Theorems.hex_5b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_ite_eq_tupleOfList_replicate_e64959fc755c
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_ite_eq_tupleOfList_replicate_e64959fc755c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:39.409926+00:00
-- url     : https://prove2.me/theorems/5b9b1aeb-31a7-574f-bee8-eee7c53be027
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle ite eq tuple Of List replicate e64959fc755c: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle ite eq tuple Of List re
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle ite eq tuple Of List replicate e64959fc755c construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle ite eq tuple Of List replicate e64959fc755c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L86-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L86-L98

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_ite_eq_tupleOfList_replicate_e64959fc755c (n k : ℕ) (hk : k ≤ n) (P Q : LocPot X) :
    (fun i : Fin n => if (i : ℕ) < k then P else Q) =
      tupleOfList n (List.replicate k P ++ List.replicate (n - k) Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«ite_eq_tupleOfList_replicate» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_ite_eq_tupleOfList_replicate_e64959fc755c
