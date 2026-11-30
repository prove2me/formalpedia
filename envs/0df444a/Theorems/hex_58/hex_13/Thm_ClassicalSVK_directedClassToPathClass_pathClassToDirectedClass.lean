-- Prove2me | Theorems.hex_58.hex_13.Thm_ClassicalSVK_directedClassToPathClass_pathClassToDirectedClass
-- name    : ClassicalSVK.directedClassToPathClass_pathClassToDirectedClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:54:43.863502+00:00
-- url     : https://prove2.me/theorems/5813815a-7985-59b4-be08-057c4d4e5ac9
-- title:
--   Classical SVK: directed Class To Path Class path Class To Directed Class
-- statement:
--   The Classical SVK construction uses the directed Class To Path Class path Class To Directed Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Categories.lean#L79-L85
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Categories.lean#L79-L85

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

theorem ClassicalSVK.directedClassToPathClass_pathClassToDirectedClass {x y : X}
    (f : Path.Homotopic.Quotient x y) :
    directedClassToPathClass (pathClassToDirectedClass f) = f := by sorry
