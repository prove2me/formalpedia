-- Prove2me | Theorems.hex_75.hex_ae.Thm_GlobalTheory_EtC_IntDescent_L1
-- name    : GlobalTheory.EtC.IntDescent.L1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:42:00.716397+00:00
-- url     : https://prove2.me/theorems/75ae4801-ca84-540a-bad8-95b73a727f93
-- title:
--   Int Descent: L1
-- statement:
--   The Int Descent construction uses the L1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechAugEqvOfIsIntegralHomOfStrictlyHenselian.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechAugEqvOfIsIntegralHomOfStrictlyHenselian.lean#L44-L59

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalenceStatement
import Definitions.hex_cb.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullbackStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationEquivOfSectionStatement
import Definitions.hex_07.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralStrictHenselianAcyclicFinitaryStatement
import Definitions.hex_f6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivOfLocallyConstantBijectiveStatement
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLocallyConstantComapAlgClosureTensorOfHStatement
import Definitions.hex_22.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyCyclotomicPrimitiveRootsOfStrictlyHenselStatement
import Definitions.hex_04.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistIsFreeRankOneOnGeneratorSectionStatement
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelwiseEquivalenceIntegralPullbackStatement
import Definitions.hex_53.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalencePullbackIntegralAffineStatement
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointAlgClosureResidueFieldOfIntegralSurjeStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAugEqvOfIsIntegralHomOfStrictlyHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.IntDescent

theorem GlobalTheory.EtC.IntDescent.L1 : ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)],
    IsUnit (q : A) → ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B],
    Eqv (ZMod q) (spMap (Algebra.TensorProduct.includeRight : B →ₐ[A] AlgebraicClosure (IsLocalRing.ResidueField A) ⊗[A] B).toRingHom) (tw q i) := by sorry
