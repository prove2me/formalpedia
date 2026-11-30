-- Prove2me | Theorems.hex_cf.hex_5c.Thm_unitIAux_double_pos_of_pos
-- name    : unitIAux.double_pos_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:14.013233+00:00
-- url     : https://prove2.me/theorems/cf5c2567-9be8-5855-8a5c-4c2c0fd7bd32
-- title:
--   unit IAux: double pos of pos
-- statement:
--   The unit IAux construction uses the double pos of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L17-L18
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L17-L18

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
set_option autoImplicit true
open scoped unitInterval
open unitIAux

theorem unitIAux.double_pos_of_pos {T : I} (hT₀ : 0 < T) : 0 < (2 * T : ℝ) := by sorry
