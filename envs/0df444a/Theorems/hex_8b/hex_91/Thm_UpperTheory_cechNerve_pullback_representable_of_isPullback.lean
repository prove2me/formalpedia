-- Prove2me | Theorems.hex_8b.hex_91.Thm_UpperTheory_cechNerve_pullback_representable_of_isPullback
-- name    : UpperTheory.cechNerve_pullback_representable_of_isPullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:43.535373+00:00
-- url     : https://prove2.me/theorems/8b9188d1-8f03-4551-b86d-4c49b5643f02
-- title:
--   Upper Theory: cech Nerve pullback representable of is Pullback
-- statement:
--   The Upper Theory construction uses the cech Nerve pullback representable of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechNervePullbackRepresentableOfIsPullback.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechNervePullbackRepresentableOfIsPullback.lean#L5-L23

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_14.hex_95.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechNervePullbackRepresentableOfIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem UpperTheory.cechNerve_pullback_representable_of_isPullback :
    ∀ {Y X Y' X' Z Z' : Scheme.{0}} (f : Y ⟶ X) (f' : Y' ⟶ X') (b : X' ⟶ X) (m : cech f' ⟶ cech f), IsPullback m (cechAug f') (cechAug f) (sch.map b) → ∀ (k : SimplexCategoryᵒᵖ) (e : yoneda.obj Z ≅ (cech f).obj k) (g : Z ⟶ X) (c : Z' ⟶ Z) (g' : Z' ⟶ X'), e.hom ≫ (cechAug f).app k = yoneda.map g → IsPullback c g' g b → ∃ e' : yoneda.obj Z' ≅ (cech f').obj k, e'.hom ≫ m.app k = yoneda.map c ≫ e.hom := by sorry
