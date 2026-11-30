-- Prove2me | Theorems.hex_a6.hex_6f.Thm_Dipath_covered_covered_split_path
-- name    : Dipath.covered.covered_split_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:06.46307+00:00
-- url     : https://prove2.me/theorems/a66f2498-a5dd-58af-9202-5501a3ff6b46
-- title:
--   covered: covered split path
-- statement:
--   If γ is a dipath that is covered, then by splitting it into two parts [0, T] and [T, 1], both parts remain covered
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L72-L77
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L72-L77

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open Dipath.covered
variable {x₀ x₁ : X}

theorem Dipath.covered.covered_split_path {γ : Dipath x₀ x₁} {hX : X₀ ∪ X₁ = Set.univ} {T : I} (hT₀ : 0 < T) (hT₁ : T < 1) (hγ : covered hX γ):
    covered hX (SplitDipath.FirstPart γ T) ∧ covered hX (SplitDipath.SecondPart γ T) := by sorry
