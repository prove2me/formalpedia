-- Prove2me | Theorems.hex_c3.hex_cb.Thm_P2M_GlobalTheory_LowerCx_polForm_bc__8be30029aab6
-- name    : P2M_GlobalTheory_LowerCx_polForm_bc__8be30029aab6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:33:59.64002+00:00
-- url     : https://prove2.me/theorems/c3cbd67b-efa1-55a1-8c56-2aedb0ae1cf4
-- title:
--   P2 M Global Theory Lower Cx pol Form bc  8be30029aab6: P2 M Global Theory Lower Cx pol Form bc  8be30029aab6
-- statement:
--   The P2 M Global Theory Lower Cx pol Form bc  8be30029aab6 construction uses the P2 M Global Theory Lower Cx pol Form bc  8be30029aab6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumericProductInequality.lean#L50-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumericProductInequality.lean#L50-L72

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
import Definitions.hex_83.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigKIsInternalOfCmType
import Definitions.hex_5b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingEigenspaceOrthogonal
import Definitions.hex_90.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerPairFormula
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrespondenceTransfer
import Definitions.hex_21.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericProductInequality
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LowerCx

theorem P2M_GlobalTheory_LowerCx_polForm_bc__8be30029aab6 {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R R' : Type} [CommRing R] [CommRing R']
    (σ : R →+* R') {X : Obj F 𝔠 (Sp R)} {X' : Obj F 𝔠 (Sp R')} {p : X'.A.left ⟶ X.A.left}
    (hX : X'.IsPullBy X (spMap σ) p) (m : GrpMor (dp0 R) (𝟙 _) X.A (dp0 R') (𝟙 _) X'.A σ (spMap σ) p) (c : 𝔠.elt)
    {ψ : LinearMap.BilinForm R (HdR X.A)} (hψ : IsPolForm (dp0 R) (𝟙 _) X.A (X.diag c) ψ) :
    ∃ ψ' : LinearMap.BilinForm R' (HdR X'.A), IsPolForm (dp0 R') (𝟙 _) X'.A (X'.diag c) ψ' ∧
      ∀ x x' y y', m.Corr x x' → m.Corr y y' → ψ' x' y' = σ (ψ x y) := by sorry

alias «GlobalTheory».«LowerCx».«polForm_bc'» := P2M_GlobalTheory_LowerCx_polForm_bc__8be30029aab6
