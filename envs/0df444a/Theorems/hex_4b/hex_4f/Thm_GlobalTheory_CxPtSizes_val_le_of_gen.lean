-- Prove2me | Theorems.hex_4b.hex_4f.Thm_GlobalTheory_CxPtSizes_val_le_of_gen
-- name    : GlobalTheory.CxPtSizes.val_le_of_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:52:14.939249+00:00
-- url     : https://prove2.me/theorems/4b4fd210-4e75-548b-b426-cd267ff4eb8e
-- title:
--   Cx Pt Sizes: val le of gen
-- statement:
--   The Cx Pt Sizes construction uses the val le of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAuxiliarySetAbelianGalois.lean#L27-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmAuxiliarySetAbelianGalois.lean#L27-L62

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_2a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceRingFractionEmbedding
import Definitions.hex_06.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliarySetFieldDataCongruenceStatement
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliarySetLAdicPlaceStatement
import Definitions.hex_97.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationSqrtNegPrimeStatement
import Definitions.hex_43.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLowerBoundProductStatement
import Definitions.hex_d2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAuxiliarySetAbelianGalois
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
set_option autoImplicit false
noncomputable section
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CxPtSizes

theorem GlobalTheory.CxPtSizes.val_le_of_gen {E : Type} [Field E] [NumberField E] (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (l : ℕ)
    (hl : (l : R) ∈ IsLocalRing.maximalIdeal R) (hl0 : (l : R) ≠ 0) (σ : E →+* FractionRing R) (ξ ξ' : E) (h0 : ξ' ≠ 0) (n : ℕ) (hn : IsUnit (n : R))
    (a : OF E) (h : (n : E) * ξ' = algebraMap (OF E) E a * ξ) :
    ξ ≠ 0 ∧ GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations.val_vp R l (σ ξ) ≤ GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations.val_vp R l (σ ξ') := by sorry
