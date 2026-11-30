-- Prove2me | Theorems.hex_90.hex_15.Thm_Dipath_covered_covered_of_covered_trans
-- name    : Dipath.covered.covered_of_covered_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:06.454983+00:00
-- url     : https://prove2.me/theorems/9015cb70-3e35-5989-954a-42a2e0eba308
-- title:
--   covered: covered of covered trans
-- statement:
--   The covered construction uses the covered of covered trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L38-L51
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L38-L51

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

theorem Dipath.covered.covered_of_covered_trans {x₂ : X} {γ₁: Dipath x₀ x₁} {γ₂ : Dipath x₁ x₂}
  {hX : X₀ ∪ X₁ = univ} (hγ : covered hX (γ₁.trans γ₂)):
    (covered hX γ₁ ∧ covered hX γ₂) := by sorry
