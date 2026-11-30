-- Prove2me | Theorems.hex_79.hex_15.Thm_ClassicalSVK_directedToClassical_naturality
-- name    : ClassicalSVK.directedToClassical_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:55:07.983567+00:00
-- url     : https://prove2.me/theorems/7915699b-7b13-576b-8ae6-272a1b6a9e2b
-- title:
--   Classical SVK: directed To Classical naturality
-- statement:
--   The Classical SVK construction uses the directed To Classical naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Naturality.lean#L18-L31
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Naturality.lean#L18-L31

import Definitions.hex_17.hex_d3.Def_ClassicalSVK_Bridge_Categories
import Definitions.hex_00.hex_f3.Def_ClassicalSVK_Bridge_Naturality
set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
universe u
open ClassicalSVK
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_12
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_13
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_14
attribute [local instance] ClassicalSVK._p2m_local_instance_c9e55bf4e7_15
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid

theorem ClassicalSVK.directedToClassical_naturality (f : dTopCat.of X ⟶ dTopCat.of Y) :
    (FundamentalCategory.fundamentalCategoryFunctor.map f).toFunctor ⋙
        directedToClassical (X := Y) =
        directedToClassical (X := X) ⋙
        (CategoryTheory.Grpd.forgetToCat.map
          (FundamentalGroupoid.fundamentalGroupoidFunctor.map
            (TopCat.ofHom f.toContinuousMap))).toFunctor := by sorry
