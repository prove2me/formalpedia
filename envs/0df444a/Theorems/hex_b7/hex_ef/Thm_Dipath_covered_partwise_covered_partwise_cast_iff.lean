-- Prove2me | Theorems.hex_b7.hex_ef.Thm_Dipath_covered_partwise_covered_partwise_cast_iff
-- name    : Dipath.covered_partwise.covered_partwise_cast_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:15.369824+00:00
-- url     : https://prove2.me/theorems/b7efb714-a0b8-5f37-a560-ec29ac7090da
-- title:
--   covered partwise: covered partwise cast iff
-- statement:
--   The covered partwise construction uses the covered partwise cast iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L115-L136
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L115-L136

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

theorem Dipath.covered_partwise.covered_partwise_cast_iff  (hX : X₀ ∪ X₁ = univ) {n : ℕ} :
    ∀ {x₀ x₁ x₀' x₁' : X} (γ : Dipath x₀ x₁) (hx₀ : x₀' = x₀) (hx₁ : x₁' = x₁),
    covered_partwise hX γ n ↔ covered_partwise hX (γ.cast hx₀ hx₁) n := by sorry
