-- Prove2me | Theorems.hex_b9.hex_17.Thm_SymBoolFunc_removed_factor_le
-- name    : SymBoolFunc.removed_factor_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:43.229758+00:00
-- url     : https://prove2.me/theorems/b917cfc7-fb43-5c4c-a575-38c60e4a596c
-- title:
--   Equation (8.9): the factor of a removed root and its moved pole, coordinate-free form
-- statement:
--   Let $z',x,\zeta,\zeta'\in\mathbb C$ and $n,s\in\mathbb R$, and put $\delta=|\zeta-\zeta'|$. Assume
--   1. $n>0$ and $\operatorname{Re}z'\ge0$;
--   2. $0\le s\le1$ and $|x|/(2n)\le s$;
--   3. $1\le|1+e^{\zeta}|\le2.25$;
--   4. $|\operatorname{Im}(\zeta-\zeta')|\le3.3$ and $\delta>0$;
--   5. $|z'|\le5\delta+3s$.
--
--   Then
--   $$\frac{\Bigl|\tfrac12\bigl(1-e^{-z'}\bigr)+\tfrac{x}{2n}\bigl(1+e^{-z'}\bigr)\Bigr|}{\Bigl|\dfrac{1-e^{\zeta-\zeta'}}{1+e^{\zeta}}\Bigr|}\le30\Bigl(1+\frac s\delta\Bigr).$$
--
--   In Step 3 of the proof of Lemma 8.1, $\zeta$ is a point of the rectangle boundary $\Gamma_\zeta$, $\zeta'=z_i$ is the logarithmic coordinate of a removed root $\lambda_i=-e^{z_i}$, $z'=z_i'$ that of its moved pole $\mu_i$, and $s=\sigma$; the numerator equals $(x-x_{\mu_i})/(n-x_{\mu_i})$ and the inner fraction of the denominator equals $(\xi-x_{\lambda_i})/(n-x_{\lambda_i})$, so this is (8.9) with the explicit constant $C=30$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, equation (8.9) in Step 3 of the proof of Lemma 8.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCountFactors.lean#L168-L231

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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors

namespace SymBoolFunc

open Complex

open scoped Real

theorem removed_factor_le {z' x ζ ζ' : ℂ} {n s : ℝ} (hn : 0 < n) (hz'0 : 0 ≤ z'.re)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : ‖x‖ / (2 * n) ≤ s) (hexp : ‖1 + Complex.exp ζ‖ ≤ 2.25)
    (hexp1 : 1 ≤ ‖1 + Complex.exp ζ‖)
    (him : |(ζ - ζ').im| ≤ 3.3) (hδ : 0 < ‖ζ - ζ'‖) (hz' : ‖z'‖ ≤ 5 * ‖ζ - ζ'‖ + 3 * s) :
    ‖(1 - Complex.exp (-z')) / 2 + x / (2 * n) * (1 + Complex.exp (-z'))‖ /
        ‖(1 - Complex.exp (ζ - ζ')) / (1 + Complex.exp ζ)‖ ≤ 30 * (1 + s / ‖ζ - ζ'‖) := by sorry

end SymBoolFunc
