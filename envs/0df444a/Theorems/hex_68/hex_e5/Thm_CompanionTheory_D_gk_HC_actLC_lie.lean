-- Prove2me | Theorems.hex_68.hex_e5.Thm_CompanionTheory_D_gk_HC_actLC_lie
-- name    : CompanionTheory.D.gk.HC.actLC_lie
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:22:23.717703+00:00
-- url     : https://prove2.me/theorems/68e5129a-f922-519c-9478-cd3f16101504
-- title:
--   HC: act LC lie
-- statement:
--   The HC construction uses the act LC lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L26-L48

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

theorem CompanionTheory.D.gk.HC.actLC_lie {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    actLC E (X * Y - Y * X) = actLC E X * actLC E Y - actLC E Y * actLC E X := by sorry
