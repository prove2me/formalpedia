-- Prove2me | Theorems.hex_bc.hex_40.Thm_GlobalTheory_EtC_RingCont_locVan
-- name    : GlobalTheory.EtC.RingCont.locVan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:55.546324+00:00
-- url     : https://prove2.me/theorems/bc4097b2-e5c6-5338-92b7-e2a75151ba15
-- title:
--   Ring Cont: loc Van
-- statement:
--   The Ring Cont construction uses the loc Van property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingCohomologyComplexContinuousFilteredColimit.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingCohomologyComplexContinuousFilteredColimit.lean#L19-L33

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyFilteredColimitOfEtaleDescentStatement
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_3c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatRefiningEtaleSurjectionStatement
import Definitions.hex_ad.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsModuleCatIffForgetIffElStatement
import Definitions.hex_71.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassPropertiesStatement
import Definitions.hex_b9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsEquivDegreeZeroCocyclesStatement
import Definitions.hex_d1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveResolutionOfEtaleFaithfullyFlatStatement
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFunctorDegreeTermAugmentedExactResolutionStatement
import Definitions.hex_ab.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCohomologyComplexContinuousFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RingCont

theorem GlobalTheory.EtC.RingCont.locVan (R : Type) [CommRing R] (F : Shv R) : ∀ n : ℤ, 0 < n → ∀ (A : CommRingCat.{0}) (z : ((MC R F).obj A).X n),
    ((MC R F).obj A).d n (n + 1) z = 0 →
    ∃ (B : CommRingCat.{0}) (g : A ⟶ B), EtFF g ∧ ∃ y : ((MC R F).obj B).X (n - 1),
      ((MC R F).obj B).d (n - 1) n y = ((MC R F).map g).f n z := by sorry
