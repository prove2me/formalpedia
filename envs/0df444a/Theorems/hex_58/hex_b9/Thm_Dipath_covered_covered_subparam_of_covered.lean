-- Prove2me | Theorems.hex_58.hex_b9.Thm_Dipath_covered_covered_subparam_of_covered
-- name    : Dipath.covered.covered_subparam_of_covered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:11.136051+00:00
-- url     : https://prove2.me/theorems/58b9adcf-5b6d-51e9-a8e9-4d56fbad65b2
-- title:
--   covered: covered subparam of covered
-- statement:
--   The covered construction uses the covered subparam of covered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L53-L59
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L53-L59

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

theorem Dipath.covered.covered_subparam_of_covered {γ : Dipath x₀ x₁} {hX : X₀ ∪ X₁ = univ} (hγ : covered hX γ) (f : D(I, I)) :
    covered hX (γ.subparam f) := by sorry
