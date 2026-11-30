-- Prove2me | Theorems.hex_af.hex_46.Thm_Fraction_pos_of_pos
-- name    : Fraction.pos_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:07:56.594276+00:00
-- url     : https://prove2.me/theorems/af465e5c-68fb-552a-9e87-692e5da300fd
-- title:
--   Fraction: pos of pos
-- statement:
--   For any `n i : ℕ` with `0 < i ≤ n`, we have that `0 < i/n`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L64-L65
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L64-L65

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.pos_of_pos {n i : ℕ} (hi : 0 < i) (hn : i ≤ n) : 0 < Fraction (lt_of_lt_of_le hi hn) hn := by sorry
