-- Prove2me | Theorems.hex_6d.hex_a8.Thm_GlobalTheory_CartanStep_altCx_dd
-- name    : GlobalTheory.CartanStep.altCx_dd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:25:38.231969+00:00
-- url     : https://prove2.me/theorems/6da897f2-36c6-488d-b236-a2dae9e78c73
-- title:
--   Cartan Step: alt Cx dd
-- statement:
--   The Cartan Step construction uses the alt Cx dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCofaceComplexOfFunctorDZeroOne.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCofaceComplexOfFunctorDZeroOne.lean#L24-L26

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

theorem GlobalTheory.CartanStep.altCx_dd (X : CosimplicialObject T) (F : T ⥤ AddCommGrpCat.{1}) (y : F.obj (X.obj (SimplexCategory.mk 0))) :
    (altCx X F).d 1 2 ((altCx X F).d 0 1 y) = 0 := by sorry
