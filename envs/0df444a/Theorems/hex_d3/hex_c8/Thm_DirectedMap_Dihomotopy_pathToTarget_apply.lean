-- Prove2me | Theorems.hex_d3.hex_c8.Thm_DirectedMap_Dihomotopy_pathToTarget_apply
-- name    : DirectedMap.Dihomotopy.pathToTarget_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:54:17.518432+00:00
-- url     : https://prove2.me/theorems/d3c8b616-8a1f-55d9-b2b5-574d373995db
-- title:
--   Dihomotopy: path To Target apply
-- statement:
--   The Dihomotopy construction uses the path To Target apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L92-L92
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L92-L92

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

theorem DirectedMap.Dihomotopy.pathToTarget_apply (s t : I) : PathToTarget γ (s, t) = γ (max s t) := by sorry
