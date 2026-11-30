-- Prove2me | Theorems.hex_7a.hex_05.Thm_MomentComparison_cubeAverage_walshLayer_fourth
-- name    : MomentComparison.cubeAverage_walshLayer_fourth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T10:40:24.522938+00:00
-- url     : https://prove2.me/theorems/7a058f66-fe26-409a-9c5a-e871cb8a9454
-- title:
--   Moment Comparison: cube Average walsh Layer fourth
-- statement:
--   The Moment Comparison construction uses the cube Average walsh Layer fourth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/XinyuanXie-hub/MomentComparison/blob/30aae604e14c2e7a22e5eb3bcd3cfd6d02f61772/MomentComparison/Walsh.lean#L223-L242
-- source:
--   https://github.com/XinyuanXie-hub/MomentComparison/blob/30aae604e14c2e7a22e5eb3bcd3cfd6d02f61772/MomentComparison/Walsh.lean#L223-L242

module
public import Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
import all Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
public import Definitions.hex_26.hex_f0.Def_MomentComparison_Walsh
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators symmDiff
open MomentComparison
open Finset

theorem MomentComparison.cubeAverage_walshLayer_fourth (n m : ℕ) :
    cubeAverage (fun x => walshLayer n m x ^ 4) =
      ∑ T : Finset (Fin n), (walshPairCount n m T : ℝ) ^ 2 := by sorry
