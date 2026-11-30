-- Prove2me | Theorems.hex_ba.hex_0f.Thm_unitIAux_double_sigma_pos_of_lt_one
-- name    : unitIAux.double_sigma_pos_of_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:13.935183+00:00
-- url     : https://prove2.me/theorems/ba0f7805-dca3-5d3c-8725-c897e12d8bb9
-- title:
--   unit IAux: double sigma pos of lt one
-- statement:
--   The unit IAux construction uses the double sigma pos of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L19-L20
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L19-L20

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
set_option autoImplicit true
open scoped unitInterval
open unitIAux

theorem unitIAux.double_sigma_pos_of_lt_one {T : I} (hT₁ : T < 1) : 0 < (2 * (1 - T) : ℝ) := by sorry
