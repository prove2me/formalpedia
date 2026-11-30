-- Prove2me | Theorems.hex_cb.hex_13.Thm_DirectedMap_Dihomotopy_sourceToPath_range
-- name    : DirectedMap.Dihomotopy.sourceToPath_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:54:17.665443+00:00
-- url     : https://prove2.me/theorems/cb13657e-b240-560c-a3af-5bc66f886833
-- title:
--   Dihomotopy: source To Path range
-- statement:
--   The Dihomotopy construction uses the source To Path range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L67-L77
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean#L67-L77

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

theorem DirectedMap.Dihomotopy.sourceToPath_range : Set.range (SourceToPath γ) = Set.range γ := by sorry
