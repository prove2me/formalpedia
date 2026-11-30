-- Prove2me | Theorems.hex_6f.hex_f4.Thm_Dipath_covered_partwise_covered_partwise_trans
-- name    : Dipath.covered_partwise.covered_partwise_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:39.978075+00:00
-- url     : https://prove2.me/theorems/6ff45f6b-d2f7-5484-83c2-58f32ac126e4
-- title:
--   covered partwise: covered partwise trans
-- statement:
--   The covered partwise construction uses the covered partwise trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L354-L387
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L354-L387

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

theorem Dipath.covered_partwise.covered_partwise_trans  {hX : X₀ ∪ X₁ = Set.univ} {n : ℕ} {x₀ x₁ x₂ : X} {γ₁ : Dipath x₀ x₁}
  {γ₂ : Dipath x₁ x₂} (hγ₁ : covered_partwise hX γ₁ n) (hγ₂ : covered_partwise hX γ₂ n) :
    covered_partwise hX (γ₁.trans γ₂) (n + n).succ := by sorry
