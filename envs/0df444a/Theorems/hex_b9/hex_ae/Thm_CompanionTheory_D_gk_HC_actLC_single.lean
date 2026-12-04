-- Prove2me | Theorems.hex_b9.hex_ae.Thm_CompanionTheory_D_gk_HC_actLC_single
-- name    : CompanionTheory.D.gk.HC.actLC_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:21:32.371432+00:00
-- url     : https://prove2.me/theorems/b9ae19f5-6283-55f1-9fe8-d484c6b79e7b
-- title:
--   HC: act LC single
-- statement:
--   The HC construction uses the act LC single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L21-L24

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
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem CompanionTheory.D.gk.HC.actLC_single (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) (x : ℂ) :
    actLC E (single a b x) = x • E a b := by sorry
