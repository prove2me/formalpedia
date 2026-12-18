-- Prove2me | Theorems.hex_ac.hex_26.Thm_GlobalTheory_LatModel_modelInt_of_latModel
-- name    : GlobalTheory.LatModel.modelInt_of_latModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:42.565303+00:00
-- url     : https://prove2.me/theorems/ac2621e8-2c78-5a5f-8129-31a06ce8c9e7
-- title:
--   Lat Model: model Int of lat Model
-- statement:
--   The Lat Model construction uses the model Int of lat Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmFieldLatticePrimeCondition.lean#L36-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmFieldLatticePrimeCondition.lean#L36-L156

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceRingFractionEmbeddingStatement
import Definitions.hex_8e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeConjugateInFieldStatement
import Definitions.hex_32.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeAboveValuationEqStatement
import Definitions.hex_38.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormsCommensurable
import Definitions.hex_c3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolFormBaseChange
import Definitions.hex_21.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorProofsFactStatement
import Definitions.hex_a0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneOverLIdeleCharacterValueStatement
import Definitions.hex_28.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexMultiplicationDeRhamFormStatement
import Definitions.hex_41.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianVarietyGoodReductionModelStatement
import Definitions.hex_ab.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsOfGoodReductionModelStatement
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAuxiliarySetAbelianGaloisStatement
import Definitions.hex_c2.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HdRFreeOfDvr
import Definitions.hex_16.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldLatticePrimeCondition
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatModel
set_option maxHeartbeats 1000000

theorem GlobalTheory.LatModel.modelInt_of_latModel : GlobalTheory.Published.PeriodComparison → GlobalTheory.Published.AbelianDeRham → GlobalTheory.Published.AbelianDualCrystal → GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex.PolarisationModule →
  GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations.Statement →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (I : Type) [Fintype I] (d : ℕ)
    (φ : I → E →+* ℂ), GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.IsFieldData d φ → ∀ (𝔣 : Ideal (OF E)) (Λ : PeriodPair), IsBaseCond 𝔣 → GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.IsIntLattice d Λ →
    ∀ (l : ℕ) [Fact l.Prime] (Q : Finset (HeightOneSpectrum (OF E))), IsFinSetSplitPlacesCoprimeConductor 𝔣 Q → (∀ q ∈ Q, (l : OF E) ∉ q.asIdeal) →
    ∀ y : (Af E)ˣ, OneOver l y → ∀ (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (Ω : ℂ), Ω ^ 12 = latDisc Λ →
      GlobalTheory.LatModel.HasLatModel φ (condQ 𝔣 Q) y l lam (a0 𝔣 l) Ω →
    ∃ (𝔠 : FracId (FR E)) (R : Subring ℂ) (_ : IsLocalRing R) (X₀ : Obj (FR E) 𝔠 (Sp R)) (δ₀ : X₀.DetGen)
      (N : I → Module.End R (HdR X₀.A)) (T : CxPt 𝔠 φ (lattice (condQ 𝔣 Q) y)) (a b : I → ℂ),
      (∀ x ∈ R, Sz l lam 0 x) ∧ (∀ q : ℚ, 0 ≤ padicValRat l q → (q : ℂ) ∈ R) ∧ admitted X₀ N ∧ T.IsOver R.subtype X₀ δ₀ N ∧
      (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ T.A i ≠ 0 ∧ Sz l lam (a0 𝔣 l) (a i / Ω) ∧
        Sz l lam (c_vp 𝔣 l + if l = d then 1 / 2 else 0) (a i * b i * (Real.sqrt d : ℝ) / (2 * Real.pi))⁻¹ ∧
        Sz l lam (c_vp 𝔣 l) (b i / (a i * T.A i))) ∧
      Sz l lam (Fintype.card I * c_vp 𝔣 l) (T.C / ∏ i, a i) := by sorry
