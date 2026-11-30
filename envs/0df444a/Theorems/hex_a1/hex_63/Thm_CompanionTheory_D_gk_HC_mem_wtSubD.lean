-- Prove2me | Theorems.hex_a1.hex_63.Thm_CompanionTheory_D_gk_HC_mem_wtSubD
-- name    : CompanionTheory.D.gk.HC.mem_wtSubD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:29:45.296457+00:00
-- url     : https://prove2.me/theorems/a163e7ba-d191-5503-9c34-b60629abfc8a
-- title:
--   HC: mem wt Sub D
-- statement:
--   The HC construction uses the mem wt Sub D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L114-L116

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

theorem CompanionTheory.D.gk.HC.mem_wtSubD {μ : Ix p q → ℚ} {y : M.V} : y ∈ wtSub M.act μ ↔ ∀ a, M.act (Eab a a) y = ((μ a : ℚ) : ℂ) • y := by sorry
