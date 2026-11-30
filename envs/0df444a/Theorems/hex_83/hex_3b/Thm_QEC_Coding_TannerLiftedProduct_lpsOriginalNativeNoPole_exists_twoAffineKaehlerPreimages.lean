-- Prove2me | Theorems.hex_83.hex_3b.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalNativeNoPole_exists_twoAffineKaehlerPreimages
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalNativeNoPole_exists_twoAffineKaehlerPreimages
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T11:13:10.119204+00:00
-- url     : https://prove2.me/theorems/833b859d-9a1e-4387-b7f2-db9270ac02b4
-- title:
--   Tanner Lifted Product: lps Original Native No Pole exists two Affine Kaehler Preimages
-- statement:
--   Construct actual zero and reciprocal affine differential preimages from native no poles at every actual filled point.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalTwoChartDifferentials.lean#L82-L93
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalTwoChartDifferentials.lean#L82-L93

import Definitions.hex_75.hex_7a.Def_QEC_Coding_ExpanderCodes_LPSOriginalZeroAffineDifferentials
import Definitions.hex_1b.hex_1f.Def_QEC_Coding_ExpanderCodes_LPSOriginalInfinityAffineDifferentials
import Definitions.hex_cc.hex_49.Def_QEC_Coding_ExpanderCodes_LPSOriginalTwoChartDifferentials
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N) (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary001
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
local notation "R" => lpsOriginalComplexNormalZeroChart N hpos
local notation "Q" => MulAction.orbitRel.Quotient
  (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary002
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary003
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary004
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary005
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary006
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary007
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary008
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary009
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary010
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary011
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary012
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary013
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary014
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary015
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary016
local notation "I" => lpsOriginalComplexNormalInfinityChart N hpos
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary017
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary018
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary019
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary020
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary021
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary022
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary023
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary024
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary025
attribute [local instance] QEC.Coding.TannerLiftedProduct.LPSOriginalTwoChartDifferentialsDictionary026

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalNativeNoPole_exists_twoAffineKaehlerPreimages
    (omega : KaehlerDifferential ℂ K)
    (h : ∀ x : LPSOriginalFilledCurve N,
      0 ≤ meromorphicOrderValuation (lpsOriginalLocalChartCenter N hN x)
        (lpsOriginalNativeCovectorToLocal N hN x
          (lpsOriginalGenericCompactMeromorphicDifferentialLinearEquiv N hpos hN omega))) :
    ∃ (tauZero : KaehlerDifferential ℂ R) (tauInfinity : KaehlerDifferential ℂ I),
      KaehlerDifferential.map ℂ ℂ R K tauZero = omega ∧
      KaehlerDifferential.map ℂ ℂ I K tauInfinity = omega := by sorry
