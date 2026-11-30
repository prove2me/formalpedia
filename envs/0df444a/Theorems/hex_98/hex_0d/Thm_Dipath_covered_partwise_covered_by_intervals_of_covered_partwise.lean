-- Prove2me | Theorems.hex_98.hex_0d.Thm_Dipath_covered_partwise_covered_by_intervals_of_covered_partwise
-- name    : Dipath.covered_partwise.covered_by_intervals_of_covered_partwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:05.106284+00:00
-- url     : https://prove2.me/theorems/980d5f1e-49b0-5e18-a36f-51ef5c695792
-- title:
--   covered partwise: covered by intervals of covered partwise
-- statement:
--   A dipath γ that satisfies `covered_partwise _ γ n` can be covered with n+1 intervals.
--    This is the converse of `covered_partwise_of_covered_by_intervals`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L179-L209
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L179-L209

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

theorem Dipath.covered_partwise.covered_by_intervals_of_covered_partwise {hX : X₀ ∪ X₁ = Set.univ} (n : ℕ) :
    ∀ {x₀ x₁ : X} {γ : Dipath x₀ x₁}, covered_partwise hX γ n → (∀ (i : ℕ) (h : i < (n+1)),
      γ.extend '' Set.Icc ((↑i)/(↑n+1)) ((↑i+1)/(↑n+1)) ⊆ X₀ ∨
      γ.extend '' Set.Icc ((↑i)/(↑n+1)) ((↑i+1)/(↑n+1)) ⊆ X₁) := by sorry
