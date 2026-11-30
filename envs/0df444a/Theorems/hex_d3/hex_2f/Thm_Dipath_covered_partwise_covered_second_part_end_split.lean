-- Prove2me | Theorems.hex_d3.hex_2f.Thm_Dipath_covered_partwise_covered_second_part_end_split
-- name    : Dipath.covered_partwise.covered_second_part_end_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:26.914499+00:00
-- url     : https://prove2.me/theorems/d32f1bca-7419-5c21-9167-a2cd4ff0beba
-- title:
--   covered partwise: covered second part end split
-- statement:
--   Let γ be a dipath covered by n+2 parts. Then the second part of γ, split by (n+1)/(n+2) is covered
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L264-L269
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L264-L269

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

theorem Dipath.covered_partwise.covered_second_part_end_split (hX : X₀ ∪ X₁ = Set.univ) {n : ℕ} {x₀ x₁ : X}
  {γ : Dipath x₀ x₁} (hγ : covered_partwise hX γ n.succ) :
    covered hX (SplitDipath.SecondPart γ $ Fraction (Nat.succ_pos n.succ) (Nat.le_succ n.succ)) := by sorry
