-- Prove2me | Theorems.hex_a9.hex_d5.Thm_ClassicalSVK_directedToClassical_comp_classicalToDirected
-- name    : ClassicalSVK.directedToClassical_comp_classicalToDirected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:55:52.787273+00:00
-- url     : https://prove2.me/theorems/a9d5bf00-f17c-53eb-ba4d-23ba02b8ba7b
-- title:
--   Classical SVK: directed To Classical comp classical To Directed
-- statement:
--   The Classical SVK construction uses the directed To Classical comp classical To Directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Iso.lean#L18-L23
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Iso.lean#L18-L23

import Definitions.hex_f8.hex_33.Def_ClassicalSVK_Bridge_Naturality2
import Definitions.hex_dc.hex_c0.Def_ClassicalSVK_Bridge_Iso
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped FundamentalCategory
universe u
open ClassicalSVK
variable {X : Type u} [TopologicalSpace X]
attribute [local instance] ClassicalSVK._p2m_local_instance_e26e69fcde_14
attribute [local instance] ClassicalSVK._p2m_local_instance_e26e69fcde_15
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid

theorem ClassicalSVK.directedToClassical_comp_classicalToDirected :
    directedToClassical (X := X) ⋙ classicalToDirected (X := X) = 𝟭 (FundamentalCategory X) := by sorry
