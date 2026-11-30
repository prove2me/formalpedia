-- Prove2me | Theorems.hex_63.hex_99.Thm_Dipath_Dihomotopy_covered_left_of_covered
-- name    : Dipath.Dihomotopy.covered_left_of_covered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:34:32.527737+00:00
-- url     : https://prove2.me/theorems/63998784-1cb8-559b-a4ed-46df41dc813a
-- title:
--   Dihomotopy: covered left of covered
-- statement:
--   If `F : γ₁ ∼ γ₂` is a dihomotopy of directed paths, and `F` is covered, then `γ₁` is covered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L394-L398
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L394-L398

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}

theorem Dipath.Dihomotopy.covered_left_of_covered {F : Dihomotopy γ₁ γ₂} {hX : X₀ ∪ X₁ = univ} (hF : covered hX F) :
    Dipath.covered hX γ₁ := by sorry
