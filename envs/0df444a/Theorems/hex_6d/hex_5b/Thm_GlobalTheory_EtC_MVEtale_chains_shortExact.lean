-- Prove2me | Theorems.hex_6d.hex_5b.Thm_GlobalTheory_EtC_MVEtale_chains_shortExact
-- name    : GlobalTheory.EtC.MVEtale.chains_shortExact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T00:14:01.004151+00:00
-- url     : https://prove2.me/theorems/6d5b81fe-3f11-5f04-9dea-c9c98b34bc15
-- title:
--   MVEtale: chains short Exact
-- statement:
--   The MVEtale construction uses the chains short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsShortExact.lean#L45-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsShortExact.lean#L45-L105

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjectiveStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_04.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExact
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBiprodInlInrBijective
import Definitions.hex_4a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoFreeEtaleMayerVietorisLeftMapStatement
import Definitions.hex_14.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeRightEpiStatement
import Definitions.hex_57.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeSequenceExactStatement
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_4c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafExcisionShortExact
import Definitions.hex_54.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MVEtale
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

theorem GlobalTheory.EtC.MVEtale.chains_shortExact (R : Type) [CommRing R] (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
    [Algebra.Etale A A'] (f : A)
    (h1 : ∀ a' : A', ∃ a : A, a' - algebraMap A A' a ∈ Ideal.span {algebraMap A A' f})
    (h2 : ∀ a : A, algebraMap A A' a ∈ Ideal.span {algebraMap A A' f} → a ∈ Ideal.span {f}) :
    ∃ w, (ShortComplex.mk (biprod.lift ((_root_.GlobalTheory.EtC.chains R).map (_root_.GlobalTheory.EtC.spMap (Localization.awayMap (algebraMap A A') f)))
      (-(_root_.GlobalTheory.EtC.chains R).map (_root_.GlobalTheory.EtC.spMap (algebraMap A' (Localization.Away (algebraMap A A' f))))))
      (biprod.desc ((_root_.GlobalTheory.EtC.chains R).map (_root_.GlobalTheory.EtC.spMap (algebraMap A (Localization.Away f)))) ((_root_.GlobalTheory.EtC.chains R).map (_root_.GlobalTheory.EtC.spMap (algebraMap A A')))) w).ShortExact := by sorry
