-- Prove2me | Theorems.hex_7a.hex_62.Thm_SymBoolFunc_rectIntegral_inv_sub
-- name    : SymBoolFunc.rectIntegral_inv_sub
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:28.471339+00:00
-- url     : https://prove2.me/theorems/7a62b293-6fd1-535e-8349-df711989db90
-- title:
--   Contour integral of $1/(\zeta-c)$ around a rectangle equals $2\pi i$
-- statement:
--   Let $z,w,c\in\mathbb C$ with
--   $$\operatorname{Re}z<\operatorname{Re}c<\operatorname{Re}w,\qquad \operatorname{Im}z<\operatorname{Im}c<\operatorname{Im}w,$$
--   so that $c$ lies in the open rectangle $R$ with lower-left corner $z$ and upper-right corner $w$. Write $\oint_{\partial R}g(\zeta)\,d\zeta$ for the positively oriented boundary integral, defined edge by edge:
--   $$\oint_{\partial R}g=\int_{\operatorname{Re}z}^{\operatorname{Re}w}\!g(s+i\operatorname{Im}z)\,ds-\int_{\operatorname{Re}z}^{\operatorname{Re}w}\!g(s+i\operatorname{Im}w)\,ds+i\int_{\operatorname{Im}z}^{\operatorname{Im}w}\!g(\operatorname{Re}w+is)\,ds-i\int_{\operatorname{Im}z}^{\operatorname{Im}w}\!g(\operatorname{Re}z+is)\,ds.$$
--   Then
--   $$\oint_{\partial R}\frac{d\zeta}{\zeta-c}=2\pi i.$$
--
--   This is the basic residue computation behind the rectangle contour calculus used for Hermite's interpolation formula on the contour $\Gamma=\varphi(\partial R)$ in Step 3 of the proof of Lemma 8.1.
--
--   **Formalization Note.** The boundary integral is `rectIntegral`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, auxiliary lemma of the Lean formalization (rectangle residue calculus), used for Hermite's formula (3.12)/(8.8) in the proof of Lemma 8.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RectangleResidues.lean#L85-L151

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

theorem rectIntegral_inv_sub {z w c : ℂ} (h1 : z.re < c.re) (h2 : c.re < w.re) (h3 : z.im < c.im)
    (h4 : c.im < w.im) : rectIntegral (fun ζ ↦ (ζ - c)⁻¹) z w = 2 * π * I := by sorry

end SymBoolFunc
