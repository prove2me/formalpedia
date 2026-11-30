-- Prove2me | Theorems.hex_73.hex_18.Thm_CompanionTheory_D_gk_HC_kFiniteAnalytic_of
-- name    : CompanionTheory.D.gk.HC.kFiniteAnalytic_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:42:13.583392+00:00
-- url     : https://prove2.me/theorems/73185e0f-f5da-570c-b23c-7deaf830ceaa
-- title:
--   HC: k Finite Analytic of
-- statement:
--   The HC construction uses the k Finite Analytic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L356-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L356-L416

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

theorem CompanionTheory.D.gk.HC.kFiniteAnalytic_of (hK : KFSm) (hW : WordBd) : GlobalTheory.Published.KFiniteAnalyticUJ := by sorry
