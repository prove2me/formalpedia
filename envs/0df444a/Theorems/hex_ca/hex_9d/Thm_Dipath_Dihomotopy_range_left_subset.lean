-- Prove2me | Theorems.hex_ca.hex_9d.Thm_Dipath_Dihomotopy_range_left_subset
-- name    : Dipath.Dihomotopy.range_left_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:56.800815+00:00
-- url     : https://prove2.me/theorems/ca9d0997-de3d-5ef9-b079-8e6ce8bcdc7d
-- title:
--   Dihomotopy: range left subset
-- statement:
--   The Dihomotopy construction uses the range left subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L380-L381
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L380-L381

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

theorem Dipath.Dihomotopy.range_left_subset (F : Dihomotopy γ₁ γ₂) : range γ₁ ⊆ range F := by sorry
