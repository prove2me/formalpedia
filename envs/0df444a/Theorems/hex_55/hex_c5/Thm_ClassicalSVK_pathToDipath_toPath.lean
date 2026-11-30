-- Prove2me | Theorems.hex_55.hex_c5.Thm_ClassicalSVK_pathToDipath_toPath
-- name    : ClassicalSVK.pathToDipath_toPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:54:44.51941+00:00
-- url     : https://prove2.me/theorems/55c50055-d276-53d4-8971-88a2dea12b9a
-- title:
--   Classical SVK: path To Dipath to Path
-- statement:
--   The Classical SVK construction uses the path To Dipath to Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Categories.lean#L33-L33
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Categories.lean#L33-L33

import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_17.hex_d3.Def_ClassicalSVK_Bridge_Categories
set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
attribute [local instance_reducible] DirectedSpace.Preorder
universe u
open ClassicalSVK
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_24
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_25
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_26
attribute [local instance] ClassicalSVK._p2m_local_instance_4516633f9f_27
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid

theorem ClassicalSVK.pathToDipath_toPath {x y : X} (p : Path x y) : (pathToDipath p).toPath = p := by sorry
