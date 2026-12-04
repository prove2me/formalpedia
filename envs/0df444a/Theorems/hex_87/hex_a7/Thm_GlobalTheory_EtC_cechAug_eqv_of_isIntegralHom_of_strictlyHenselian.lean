-- Prove2me | Theorems.hex_87.hex_a7.Thm_GlobalTheory_EtC_cechAug_eqv_of_isIntegralHom_of_strictlyHenselian
-- name    : GlobalTheory.EtC.cechAug_eqv_of_isIntegralHom_of_strictlyHenselian
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:42:37.912519+00:00
-- url     : https://prove2.me/theorems/87a7cb39-40c6-55c5-ba9a-092867e1b56a
-- title:
--   Et C: cech Aug eqv of is Integral Hom of strictly Henselian
-- statement:
--   The Et C construction uses the cech Aug eqv of is Integral Hom of strictly Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechAugEqvOfIsIntegralHomOfStrictlyHenselian.lean#L67-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechAugEqvOfIsIntegralHomOfStrictlyHenselian.lean#L67-L90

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
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open IntDescent

theorem GlobalTheory.EtC.cechAug_eqv_of_isIntegralHom_of_strictlyHenselian : ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A], SH A → IsUnit (q : A) →
    ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of A)), IsIntegralHom g → Surjective g → Eqv _ (cechAug g) (tw q i) := by sorry
