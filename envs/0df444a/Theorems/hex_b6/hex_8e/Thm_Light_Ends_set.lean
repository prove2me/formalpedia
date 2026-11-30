-- Prove2me | Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
-- name    : Light.Ends.set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:19:37.671544+00:00
-- url     : https://prove2.me/theorems/b68e6806-aafe-401f-9879-961ced3eb018
-- title:
--   Ends: set
-- statement:
--   The Ends construction uses the set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Logic.lean#L97-L99
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Logic.lean#L97-L99

module
public import Definitions.hex_4d.hex_f8.Def_Submission_ThreeSumApsp_Lang_Syntax
public import Definitions.hex_f8.hex_c5.Def_Submission_ThreeSumApsp_Util_Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Ring
public import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}

theorem Light.Ends.set {σ T x e} {Q : State → Prop} (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) : Ends lim P d (.set x e) σ T Q := by sorry
