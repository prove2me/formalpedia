-- Prove2me | Theorems.hex_51.hex_26.Thm_CompanionTheory_D_gk_HC_twLC_apply
-- name    : CompanionTheory.D.gk.HC.twLC_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:30:10.96388+00:00
-- url     : https://prove2.me/theorems/51265ef0-118e-5ebc-810e-8ca3c2215b63
-- title:
--   HC: tw LC apply
-- statement:
--   The HC construction uses the tw LC apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L61-L62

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
variable {p q : ℕ}

theorem CompanionTheory.D.gk.HC.twLC_apply (E : Fin (p + q) → Fin (p + q) → Module.End ℂ M) (j : ℕ) (Z : Mat p q) (v : M) :
    twLC E j Z v = actM E (rx Z) v + ((j : ℂ) * (Z.trace / 2)) • v := by sorry
