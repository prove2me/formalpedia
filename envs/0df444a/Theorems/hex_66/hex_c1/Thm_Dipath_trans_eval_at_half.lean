-- Prove2me | Theorems.hex_66.hex_c1.Thm_Dipath_trans_eval_at_half
-- name    : Dipath.trans_eval_at_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:05.545905+00:00
-- url     : https://prove2.me/theorems/66c1fec6-69c7-54ae-b6b5-086826d87cdf
-- title:
--   Dipath: trans eval at half
-- statement:
--   The Dipath construction uses the trans eval at half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L181-L184
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L181-L184

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath
set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)

theorem Dipath.trans_eval_at_half (γ : Dipath x y) (γ' : Dipath y z) :
    (γ.trans γ') (Fraction.ofPos two_pos) = y := by sorry
