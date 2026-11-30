-- Prove2me | Theorems.hex_d5.hex_a1.Thm_unitIAux_double_mem_I
-- name    : unitIAux.double_mem_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:13.394138+00:00
-- url     : https://prove2.me/theorems/d5a1500c-29bd-5fd7-ad3d-c9480cdb89a6
-- title:
--   unit IAux: double mem I
-- statement:
--   The unit IAux construction uses the double mem I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L22-L27
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L22-L27

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
set_option autoImplicit true
open scoped unitInterval
open unitIAux

theorem unitIAux.double_mem_I {t : I} (ht : ↑t ≤ (2⁻¹ : ℝ)) : 2 * (t : ℝ) ∈ I := by sorry
