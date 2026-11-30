-- Prove2me | Theorems.hex_7e.hex_0a.Thm_Dipath_covered_partwise_covered_partwise_of_covered
-- name    : Dipath.covered_partwise.covered_partwise_of_covered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:12.46756+00:00
-- url     : https://prove2.me/theorems/7e0af846-d00f-5bf1-9159-2cc8a05c4acf
-- title:
--   covered partwise: covered partwise of covered
-- statement:
--   If γ is a dipath that is fully covered, then it is also partwise covered for all n ∈ ℕ
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L100-L113
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L100-L113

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
open covered
open Dipath.covered_partwise

theorem Dipath.covered_partwise.covered_partwise_of_covered {hX : X₀ ∪ X₁ = Set.univ} (n : ℕ) :
    ∀ {x₀ x₁ : X} {γ : Dipath x₀ x₁}, covered hX γ → covered_partwise hX γ n := by sorry
