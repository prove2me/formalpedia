-- Prove2me | Theorems.hex_af.hex_cf.Thm_GlobalTheory_Div_ConjugateOrderConductor_conj_orderC_bot
-- name    : GlobalTheory.Div.ConjugateOrderConductor.conj_orderC_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:16:44.226459+00:00
-- url     : https://prove2.me/theorems/afcfde5c-413c-5486-ac76-7a3f5eaa17d1
-- title:
--   Conjugate Order Conductor: conj order C bot
-- statement:
--   The Conjugate Order Conductor construction uses the conj order C bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateOrderConductor.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateOrderConductor.lean#L30-L43

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_d5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormsCommensurableStatement
import Definitions.hex_5d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypePeriodIntegralFirst
import Definitions.hex_77.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypePeriodIntegralSecond
import Definitions.hex_ea.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypePeriodConjugateIntegral
import Definitions.hex_56.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAuxiliarySetReductionGood
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypePeriodProductIntegral
import Definitions.hex_9d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypePeriodIntegralThird
import Definitions.hex_61.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateOrderConductor
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.ConjugateOrderConductor
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations

theorem GlobalTheory.Div.ConjugateOrderConductor.conj_orderC_bot {E : Type} [Field E] [NumberField E] [IsCMField E] (a : orderC (⊥ : Ideal (OF E))) :
    IsCMField.complexConj E (a : E) = (a : E) := by sorry
