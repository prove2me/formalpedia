-- Prove2me | Theorems.hex_b9.hex_e5.Thm_GlobalTheory_RealMult_PolScale_nat_mul_polForm_eq_of_smul_eq
-- name    : GlobalTheory.RealMult.PolScale.nat_mul_polForm_eq_of_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:18.662819+00:00
-- url     : https://prove2.me/theorems/b9e5bd9d-b288-5d0a-a40f-0be6db28ecbc
-- title:
--   Pol Scale: nat mul pol Form eq of smul eq
-- statement:
--   The Pol Scale construction uses the nat mul pol Form eq of smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliarySetFieldDataCongruence.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliarySetFieldDataCongruence.lean#L32-L55

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_38.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormsCommensurable
import Definitions.hex_21.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericProductInequality
import Definitions.hex_62.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealEmbeddingOrdering
import Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalAppellHumbertRealMultStatement
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_73.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeTraceImaginaryPartStatement
import Definitions.hex_19.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionalTraceRepresentationStatement
import Definitions.hex_86.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHermitianTraceFormIntegralStatement
import Definitions.hex_fe.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliarySetFieldDataCongruence
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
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
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.PolScale
open GlobalTheory.AbDual

theorem GlobalTheory.RealMult.PolScale.nat_mul_polForm_eq_of_smul_eq (H : GlobalTheory.Published.AbelianDeRham) {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
    {R : Type} [CommRing R] (X : Obj F 𝔠 (Sp R)) (c c₀ : 𝔠.elt) (n : ℕ) (t : 𝓞 F) (e : (n : 𝓞 F) • c = t • c₀)
    (ψ ψ₀ : LinearMap.BilinForm R (HdR X.A)) (hψ : IsPolForm (dp0 R) (𝟙 _) X.A (X.diag c) ψ)
    (hψ₀ : IsPolForm (dp0 R) (𝟙 _) X.A (X.diag c₀) ψ₀) :
    ∀ x y, (n : R) * ψ x y = ψ₀ x (act (dp0 R) (𝟙 _) X.rm t y) := by sorry
