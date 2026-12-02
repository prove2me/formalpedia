-- Prove2me | Theorems.hex_cf.hex_c7.Thm_GlobalTheory_CartanStep_alternatingCofaceComplexOfFunctor_d_zero_one
-- name    : GlobalTheory.CartanStep.alternatingCofaceComplexOfFunctor_d_zero_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:24:56.245442+00:00
-- url     : https://prove2.me/theorems/cfc75449-0564-5031-83b9-a264262faff6
-- title:
--   Cartan Step: alternating Coface Complex Of Functor d zero one
-- statement:
--   The Cartan Step construction uses the alternating Coface Complex Of Functor d zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCofaceComplexOfFunctorDZeroOne.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCofaceComplexOfFunctorDZeroOne.lean#L10-L16

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_64.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCofaceComplexOfFunctorDZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanStep
variable {T : Type 1} [Category.{0} T]

theorem GlobalTheory.CartanStep.alternatingCofaceComplexOfFunctor_d_zero_one (X : CosimplicialObject T) (F : T ⥤ AddCommGrpCat.{1}) (y : F.obj (X.obj (SimplexCategory.mk 0))) :
    (altCx X F).d 0 1 y = F.map (X.δ (n := 0) 0) y - F.map (X.δ (n := 0) 1) y := by sorry
