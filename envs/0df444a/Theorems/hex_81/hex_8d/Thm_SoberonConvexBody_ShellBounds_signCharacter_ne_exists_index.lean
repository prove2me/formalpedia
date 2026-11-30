-- Prove2me | Theorems.hex_81.hex_8d.Thm_SoberonConvexBody_ShellBounds_signCharacter_ne_exists_index
-- name    : SoberonConvexBody.ShellBounds.signCharacter_ne_exists_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:08.755134+00:00
-- url     : https://prove2.me/theorems/818dee62-69b8-5193-af07-e3a53b4815dc
-- title:
--   Shell Bounds: sign Character ne exists index
-- statement:
--   The Shell Bounds construction uses the sign Character ne exists index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L29-L40
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L29-L40

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.signCharacter_ne_exists_index (c : HyperplaneCfg) (q : Fin 4 -> E4)
    (I : Walsh4.Index) (x : E4)
    (hne : Cells.signCharacter c I x ≠ Cells.signCharacter ⟨q, fun _ => 0⟩ I x) :
    ∃ i : Fin 4, closedSign (inner Real x (c.normal i) - c.offset i) ≠
      closedSign (inner Real x (q i)) := by sorry
