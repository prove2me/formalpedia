-- Prove2me | Theorems.hex_55.hex_78.Thm_CompanionTheory_D_gk_HC_comm_EabD
-- name    : CompanionTheory.D.gk.HC.comm_EabD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:28.899242+00:00
-- url     : https://prove2.me/theorems/557828df-bfda-544d-ae46-bdba013ff8d0
-- title:
--   HC: comm Eab D
-- statement:
--   The HC construction uses the comm Eab D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L118-L125

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
import Definitions.hex_1e.hex_4e.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH
variable {p q : ℕ} {M : GKMod p q}

theorem CompanionTheory.D.gk.HC.comm_EabD (c a b : Ix p q) :
    Eab c c * Eab a b - Eab a b * Eab c c = ((if c = a then 1 else 0) - (if c = b then 1 else 0) : ℂ) • Eab a b := by sorry
