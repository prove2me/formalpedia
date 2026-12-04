-- Prove2me | Theorems.hex_71.hex_0e.Thm_CompanionTheory_D_gk_HC_harish_chandra_first_clause
-- name    : CompanionTheory.D.gk.HC.harish_chandra_first_clause
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:30:35.407019+00:00
-- url     : https://prove2.me/theorems/710ed190-a7ec-5d3b-81da-123f90498556
-- title:
--   HC: harish chandra first clause
-- statement:
--   The HC construction uses the harish chandra first clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L141-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L141-L276

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq IsKC Eab wtSub hwSub posC)

theorem CompanionTheory.D.gk.HC.harish_chandra_first_clause (hD : ForIrr fun _ ε H _ _ σ => Dense {v : H | Formalism.MainNotions.S.IsKFin ε σ v})
    (hS : KFSm) (hW : IntWts) (hI : UIrr) (hA : UAdm) (hDe : Descend) : Clause1 := by sorry
