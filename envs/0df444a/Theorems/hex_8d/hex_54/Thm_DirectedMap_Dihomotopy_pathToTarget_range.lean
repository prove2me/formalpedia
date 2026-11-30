-- Prove2me | Theorems.hex_8d.hex_54.Thm_DirectedMap_Dihomotopy_pathToTarget_range
-- name    : DirectedMap.Dihomotopy.pathToTarget_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:54:16.546606+00:00
-- url     : https://prove2.me/theorems/8d54a29e-00fa-5553-ab19-3c7a2e9a35b5
-- title:
--   Dihomotopy: path To Target range
-- statement:
--   The Dihomotopy construction uses the path To Target range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L94-L104
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L94-L104

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
set_option autoImplicit true
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {x y : X} (γ : Dipath x y)

theorem DirectedMap.Dihomotopy.pathToTarget_range : Set.range (PathToTarget γ) = Set.range γ := by sorry
