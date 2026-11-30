-- Prove2me | Theorems.hex_ae.hex_4c.Thm_GlobalTheory_Kg_trOp_apply
-- name    : GlobalTheory.Kg.trOp_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:22.710495+00:00
-- url     : https://prove2.me/theorems/ae4c1165-e58b-494d-8a10-b6e5feb7e7bb
-- title:
--   Kg: tr Op apply
-- statement:
--   The Kg construction uses the tr Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L151-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L151-L152

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {M : Type} [AddCommGroup M] [Module ℂ M] {d : ℕ}

theorem GlobalTheory.Kg.trOp_apply {ε : T → Fin n → Bool} (E : T → Fin n → Fin n → Module.End ℂ M) (x : NC ε) :
    trOp E x = E x.1.1 x.1.2.2 x.1.2.1 := by sorry
