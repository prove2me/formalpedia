-- Prove2me | Theorems.hex_9f.hex_78.Thm_unitIAux_has_T_half
-- name    : unitIAux.has_T_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:29.596694+00:00
-- url     : https://prove2.me/theorems/9f78400a-a09f-555d-b8a7-36cf34ae1378
-- title:
--   unit IAux: has T half
-- statement:
--   The unit IAux construction uses the has T half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L50-L77
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L50-L77

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
set_option autoImplicit true
open scoped unitInterval
open unitIAux
noncomputable section

theorem unitIAux.has_T_half {t₀ t₁ : I} (γ : Path t₀ t₁) (ht₀ : ↑t₀ < (2⁻¹ : ℝ)) (ht₁ : ↑t₁ > (2⁻¹ : ℝ)) :
  ∃ (T : I),  0 < T ∧ T < 1 ∧ (γ T) = half_I := by sorry
