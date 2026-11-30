-- Prove2me | Theorems.hex_71.hex_36.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalInfinityNormalizationAffineBaseChangeIso_constantRingHomProjection
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityNormalizationAffineBaseChangeIso_constantRingHomProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T07:00:16.857829+00:00
-- url     : https://prove2.me/theorems/71360bf1-bf80-4976-b82c-0f3589dd118a
-- title:
--   Tanner Lifted Product: lps Original Infinity Normalization Affine Base Change Iso constant Ring Hom Projection
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Infinity Normalization Affine Base Change Iso constant Ring Hom Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNormalizationBaseChange.lean#L175-L179
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNormalizationBaseChange.lean#L175-L179

import Definitions.hex_32.hex_cc.Def_QEC_Coding_ExpanderCodes_LPSOriginalComplexNormalCharts
import Definitions.hex_88.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_ChartBaseChange
import Definitions.hex_00.hex_88.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizationBaseChange
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QEC.Coding.AlgebraicGeometry.NormalizationBaseChange
open scoped TensorProduct
noncomputable section
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary001
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary002
variable (N : ℕ) [NeZero N] (hN : 0 < N)
local notation "JQ" => FractionRing (Polynomial ℚ)
local notation "JC" => FractionRing (Polynomial ℂ)
local notation "FQ" => lpsOriginalGeneratedFunctionFieldQ N hN
local notation "FC" => lpsOriginalGeneratedFunctionField N hN
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary003
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary004
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary005
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary006
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary007
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary008
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary009
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary010
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary011
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary012
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary013
local notation "ICL" => integralClosure (LaurentPolynomial ℂ) FC
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary014
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary015
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeDictionary016
local notation "IC0" => integralClosure (Polynomial ℂ) FC
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeZeroComplexAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeZeroIntegerAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeZeroIntegerModule
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeZeroSelfAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeZeroSelfSMul
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeZeroSelfModule
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeZeroIntegerSelfTower
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeLaurentSelfAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeLaurentSelfSMul
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeLaurentSelfModule
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeLaurentIntegerSelfTower
attribute [local irreducible] lpsOriginalIntegerLaurentChartComplexNormalizationAlgEquiv
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinityPolynomialAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinityComplexPolynomialTower
local notation "ICInfinity" => integralClosure (Polynomial ℂ) FC
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinityComplexAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinityIntegerAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinityIntegerModule
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinitySelfAlgebra
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinitySelfSMul
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinitySelfModule
attribute [local instance] QEC.Coding.TannerLiftedProduct.affineBaseChangeInfinityIntegerSelfTower

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalInfinityNormalizationAffineBaseChangeIso_constantRingHomProjection :
    (lpsOriginalInfinityNormalizationAffineBaseChangeIso N hN).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (lpsOriginalComplexInfinityConstantRingHom N hN)) := by sorry
