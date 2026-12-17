-- Prove2me | Theorems.hex_7e.hex_0a.Thm_GlobalTheory_TChart_Taut_t_mem_ne_zero
-- name    : GlobalTheory.TChart.Taut.t_mem_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:31.780106+00:00
-- url     : https://prove2.me/theorems/7e0a7541-39ac-564f-8260-b972bfab08c9
-- title:
--   Taut: t mem ne zero
-- statement:
--   The Taut construction uses the t mem ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L23-L24

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_9e.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsComplAtPowerSeriesC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.TChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {φ : GlobalTheory.LocM.InvFun ℤ}

theorem GlobalTheory.TChart.Taut.t_mem_ne_zero (C : Taut ζ g n φ) (k : Fin C.m) : C.t k ∈ maximalIdeal C.R ∧ C.t k ≠ 0 := by sorry
