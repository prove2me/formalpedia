-- Prove2me | Theorems.hex_88.hex_a8.Thm_CompanionTheory_D_gk_HC_hcm_of
-- name    : CompanionTheory.D.gk.HC.hcm_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:19:55.74231+00:00
-- url     : https://prove2.me/theorems/88a84807-5d55-5979-ad80-d1e6e334321a
-- title:
--   HC: hcm of
-- statement:
--   The HC construction uses the hcm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/Clause1.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/Clause1.lean#L86-L88

import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a7.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FinalExists
import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod)

theorem CompanionTheory.D.gk.HC.hcm_of (h1 : Clause1) (h2 : Clause2) (h3 : Clause3) (h4 : GlobalTheory.Published.KFiniteAnalyticUJ) :
    GlobalTheory.Published.HarishChandraModules := by sorry
