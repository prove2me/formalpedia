-- Prove2me | Theorems.hex_c6.hex_6a.Thm_DihomToPathDihom_dihom_to_path_dihom_range
-- name    : DihomToPathDihom.dihom_to_path_dihom_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:54:17.119806+00:00
-- url     : https://prove2.me/theorems/c66a102c-e2ff-5b6d-a0c0-d9a9ec307b14
-- title:
--   Dihom To Path Dihom: dihom to path dihom range
-- statement:
--   The Dihom To Path Dihom construction uses the dihom to path dihom range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L184-L207
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L184-L207

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
set_option autoImplicit true
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
open DihomToPathDihom
variable {X : dTopCat} {f g : D(I, X)}

theorem DihomToPathDihom.dihom_to_path_dihom_range (F : Dihomotopy f g) :
    Set.range (dihom_to_path_dihom F) ⊆ Set.range F := by sorry
