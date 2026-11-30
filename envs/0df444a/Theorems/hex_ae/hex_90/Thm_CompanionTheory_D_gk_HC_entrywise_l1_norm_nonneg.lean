-- Prove2me | Theorems.hex_ae.hex_90.Thm_CompanionTheory_D_gk_HC_entrywise_l1_norm_nonneg
-- name    : CompanionTheory.D.gk.HC.entrywise_l1_norm_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:41:59.6755+00:00
-- url     : https://prove2.me/theorems/ae909e47-35b0-5313-b9c7-9929aa054712
-- title:
--   HC: entrywise l1 norm nonneg
-- statement:
--   The HC construction uses the entrywise l1 norm nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L78-L80

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem CompanionTheory.D.gk.HC.entrywise_l1_norm_nonneg (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ l1 X := by sorry
