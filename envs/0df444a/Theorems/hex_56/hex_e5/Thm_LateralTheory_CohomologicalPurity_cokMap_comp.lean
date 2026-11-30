-- Prove2me | Theorems.hex_56.hex_e5.Thm_LateralTheory_CohomologicalPurity_cokMap_comp
-- name    : LateralTheory.CohomologicalPurity.cokMap_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:33.055168+00:00
-- url     : https://prove2.me/theorems/56e5d97c-8bf7-58de-a108-a2565c76ccb4
-- title:
--   Cohomological Purity: cok Map comp
-- statement:
--   The Cohomological Purity construction uses the cok Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L21-L25

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
variable {C : Type*} [Category C] [Abelian C]

theorem LateralTheory.CohomologicalPurity.cokMap_comp {A B A' B' A'' B'' : C} (f : A ⟶ B) (f' : A' ⟶ B') (f'' : A'' ⟶ B'')
    (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ f') (a' : A' ⟶ A'') (b' : B' ⟶ B'') (w' : f' ≫ b' = a' ≫ f'') :
    cokernel.map f f' a b w ≫ cokernel.map f' f'' a' b' w' =
      cokernel.map f f'' (a ≫ a') (b ≫ b') (by rw [← Category.assoc, w, Category.assoc, w', Category.assoc]) := by sorry
