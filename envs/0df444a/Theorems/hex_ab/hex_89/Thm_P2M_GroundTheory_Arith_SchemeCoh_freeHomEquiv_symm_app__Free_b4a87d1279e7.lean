-- Prove2me | Theorems.hex_ab.hex_89.Thm_P2M_GroundTheory_Arith_SchemeCoh_freeHomEquiv_symm_app__Free_b4a87d1279e7
-- name    : P2M_GroundTheory_Arith_SchemeCoh_freeHomEquiv_symm_app__Free_b4a87d1279e7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:18:04.531876+00:00
-- url     : https://prove2.me/theorems/ab896a98-357f-433a-9f2e-b41cd4e6a64c
-- title:
--   P2 M Ground Theory Arith Scheme Coh free Hom Equiv symm app  Free b4a87d1279e7: P2 M Ground Theory Arith Scheme Coh free Hom Equiv symm app  Free b4a87d1279e7
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh free Hom Equiv symm app  Free b4a87d1279e7 construction uses the P2 M Ground Theory Arith Scheme Coh free Hom Equiv symm app  Free b4a87d1279e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Generation.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Generation.lean#L31-L40

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}

theorem P2M_GroundTheory_Arith_SchemeCoh_freeHomEquiv_symm_app__Free_b4a87d1279e7 (F : X.Modules) {κ : Type u} (t : κ → F.sections) (k : κ)
    (W : X.Opens) (a : Γ(X, W)) :
    (F.freeHomEquiv.symm t).val.app (op W) ((SheafOfModules.ιFree k).val.app (op W) a) =
      a • (show Γ(F, W) from (t k).val (op W)) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«freeHomEquiv_symm_app_ιFree» := P2M_GroundTheory_Arith_SchemeCoh_freeHomEquiv_symm_app__Free_b4a87d1279e7
