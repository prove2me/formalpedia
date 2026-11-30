-- Prove2me | Theorems.hex_49.hex_29.Thm_CompanionTheory_D_gk_HC_exp_theta_A
-- name    : CompanionTheory.D.gk.HC.exp_theta_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:41:59.634092+00:00
-- url     : https://prove2.me/theorems/4929ab0f-1c07-5d17-b902-826fb54a301a
-- title:
--   HC: exp theta A
-- statement:
--   The HC construction uses the exp theta A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L214-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L214-L230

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

theorem CompanionTheory.D.gk.HC.exp_theta_A {Y : Matrix (Fin n) (Fin n) ℂ} (h : NormedSpace.exp Y ∈ Formalism.MainNotions.S.UJset ε) :
    NormedSpace.exp (Jm ε * (-Yᴴ) * Jm ε) = NormedSpace.exp Y := by sorry
