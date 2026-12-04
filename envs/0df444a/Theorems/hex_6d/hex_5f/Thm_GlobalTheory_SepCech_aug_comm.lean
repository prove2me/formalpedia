-- Prove2me | Theorems.hex_6d.hex_5f.Thm_GlobalTheory_SepCech_aug_comm
-- name    : GlobalTheory.SepCech.aug_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:40:34.622941+00:00
-- url     : https://prove2.me/theorems/6d5f20e8-761d-512d-8d68-4df28cf9d841
-- title:
--   Sep Cech: aug comm
-- statement:
--   The Sep Cech construction uses the aug comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechAugmentationSepClosureIsEquivalence.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechAugmentationSepClosureIsEquivalence.lean#L17-L23

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_29.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomologyStatement
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCohomologyContinuousOnConeOfLevelwiseStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitFiniteSubextensionRingCoconeStatement
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitFiniteSubextensionSpecArrowConeStatement
import Definitions.hex_b5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelPreservesCofilteredLimitStatement
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityCofilteredLimitRepresentedAffineStatement
import Definitions.hex_4a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapSmoothSurjectiveOfIsSeparableStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationSepClosureIsEquivalence
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_EtC_ResBasic_aug_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.SepCech

theorem GlobalTheory.SepCech.aug_comm {Y Y' X : Scheme.{0}} (f : Y ⟶ X) (g : Y' ⟶ X) (u : yoneda.obj Y ⟶ yoneda.obj Y')
    (w : u ≫ yoneda.map g = yoneda.map f ≫ 𝟙 _) :
    SimplicialObject.cechNerve.map (Arrow.homMk u (𝟙 _) w : Arrow.mk (yoneda.map f) ⟶ Arrow.mk (yoneda.map g)) ≫ cechAug g =
      cechAug f := by sorry
