-- Prove2me | Theorems.hex_7b.hex_2c.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCompatibleAffine_existsUnique_globalSection
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalCompatibleAffine_existsUnique_globalSection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T11:43:08.110198+00:00
-- url     : https://prove2.me/theorems/7b2cdb66-4c55-42a0-a7a2-83f4e2704a51
-- title:
--   Tanner Lifted Product: lps Original Compatible Affine exists Unique global Section
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Compatible Affine exists Unique global Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNativeGlobalDifferentials.lean#L161-L183
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNativeGlobalDifferentials.lean#L161-L183

import Definitions.hex_31.hex_10.Def_QEC_Coding_AlgebraicGeometry_Differentials_AffineChartDescent
import Definitions.hex_21.hex_63.Def_QEC_Coding_ExpanderCodes_LPSOriginalDifferentialImages
import Definitions.hex_c5.hex_61.Def_QEC_Coding_ExpanderCodes_LPSOriginalDifferentialSheaf
import Definitions.hex_47.hex_b4.Def_QEC_Coding_ExpanderCodes_LPSOriginalAffineKaehlerCompatibility
import Definitions.hex_37.hex_c3.Def_QEC_Coding_ExpanderCodes_LPSOriginalNativeGlobalDifferentials
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open CategoryTheory _root_.AlgebraicGeometry Opposite QEC.Coding.AlgebraicGeometry
open scoped _root_.AlgebraicGeometry
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N)
local notation "R" => lpsOriginalComplexNormalZeroChart N hpos
local notation "I" => lpsOriginalComplexNormalInfinityChart N hpos
local notation "T" => lpsOriginalComplexNormalLaurentChart N hpos
local notation "X" => lpsOriginalComplexNormalGluedScheme N hpos
local notation "c" => lpsOriginalComplexNormalGlobalConstantMap N hpos
local notation "Omega" => lpsOriginalComplexNormalDifferentialSheaf N hpos
local notation "f0" => lpsOriginalComplexNormalGluedChartMap N hpos false
local notation "f1" => lpsOriginalComplexNormalGluedChartMap N hpos true
local notation "q0" => CommRingCat.ofHom (lpsOriginalComplexNormalZeroToLaurent N hpos)
local notation "q1" => CommRingCat.ofHom (lpsOriginalComplexNormalInfinityToLaurent N hpos)
attribute [local instance] lpsOriginalZeroChartDifferentialAlgebra
  lpsOriginalInfinityChartDifferentialAlgebra lpsOriginalZeroChartDifferentialSMul
  lpsOriginalZeroChartDifferentialModule lpsOriginalZeroChartDifferentialSMulComm
  lpsOriginalZeroChartOmegaSMul lpsOriginalZeroChartOmegaModule
  lpsOriginalInfinityChartDifferentialSMul lpsOriginalInfinityChartDifferentialModule
  lpsOriginalInfinityChartDifferentialSMulComm lpsOriginalInfinityChartOmegaSMul
  lpsOriginalInfinityChartOmegaModule
  LPSOriginalAffineKaehlerCompatibilityDictionary028
  LPSOriginalAffineKaehlerCompatibilityDictionary029
  LPSOriginalAffineKaehlerCompatibilityDictionary030
  LPSOriginalAffineKaehlerCompatibilityDictionary031
  LPSOriginalAffineKaehlerCompatibilityDictionary032
  LPSOriginalAffineKaehlerCompatibilityDictionary033
  LPSOriginalAffineKaehlerCompatibilityDictionary038
  LPSOriginalAffineKaehlerCompatibilityDictionary039
  LPSOriginalAffineKaehlerCompatibilityDictionary040
  LPSOriginalAffineKaehlerCompatibilityDictionary042
  LPSOriginalAffineKaehlerCompatibilityDictionary043
  LPSOriginalAffineKaehlerCompatibilityDictionary044
  LPSOriginalAffineKaehlerCompatibilityDictionary045
  LPSOriginalAffineKaehlerCompatibilityDictionary047
  LPSOriginalAffineKaehlerCompatibilityDictionary048
  LPSOriginalAffineKaehlerCompatibilityDictionary049
  LPSOriginalAffineKaehlerCompatibilityDictionary051
  LPSOriginalAffineKaehlerCompatibilityDictionary052
  LPSOriginalAffineKaehlerCompatibilityDictionary053
  LPSOriginalAffineKaehlerCompatibilityDictionary054
attribute [local instance] originalZeroLaurentRestrictionOpen originalInfinityLaurentRestrictionOpen
attribute [local instance] QEC.Coding.TannerLiftedProduct.originalNativeGlobalZeroOpen
attribute [local instance] QEC.Coding.TannerLiftedProduct.originalNativeGlobalInfinityOpen
attribute [local instance] QEC.Coding.TannerLiftedProduct.originalNativeGlobalLaurentCompositeOpen
local notation "U" => Functor.obj (Scheme.Hom.opensFunctor (f0)) ⊤
local notation "V" => Functor.obj (Scheme.Hom.opensFunctor (f1)) ⊤
local notation "W" => Functor.obj (Scheme.Hom.opensFunctor (Spec.map (q0) ≫ (f0))) ⊤

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalCompatibleAffine_existsUnique_globalSection
    (a : KaehlerDifferential ℂ R) (b : KaehlerDifferential ℂ I)
    (hcompat : KaehlerDifferential.map ℂ ℂ R T a = KaehlerDifferential.map ℂ ℂ I T b) :
    ∃! z : Γ(Omega, ⊤),
      (Omega).presheaf.map (homOfLE le_top : U ⟶ ⊤).op z =
        (lpsOriginalZeroImageFromKaehler N hpos).hom a ∧
      (Omega).presheaf.map (homOfLE le_top : V ⟶ ⊤).op z =
        (lpsOriginalInfinityImageFromKaehler N hpos).hom b := by sorry
