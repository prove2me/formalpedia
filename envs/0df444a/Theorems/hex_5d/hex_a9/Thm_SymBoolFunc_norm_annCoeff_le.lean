-- Prove2me | Theorems.hex_5d.hex_a9.Thm_SymBoolFunc_norm_annCoeff_le
-- name    : SymBoolFunc.norm_annCoeff_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:16.168833+00:00
-- url     : https://prove2.me/theorems/5da956c7-cd21-5db8-968a-da324414c7fb
-- title:
--   Cauchy bound for the Taylor coefficients $\mathsf g_j$ of $A(\lambda(x))/Q(x)$
-- statement:
--   Let $A=\sum_iA_iz^i$ be a complex polynomial with $\|A\|_1=\sum_i|A_i|$, let $n\ge0$ be an integer, let $u>0$, and let $Z$ be a finite multiset of complex numbers with $|u-\zeta|\ge\frac78u$ for every $\zeta\in Z$; write $|Z|$ for its size counted with multiplicity. Put
--   $$Q(x)=\prod_{\zeta\in Z}\frac{x-\zeta}{u-\zeta},\qquad \lambda(x)=\frac{x-n}{x+n},$$
--   and let $\mathsf g_j$ be the $j$-th Taylor coefficient at $x=u$ of $A(\lambda(x))/Q(x)$. Then for every $j\ge0$,
--   $$|\mathsf g_j|\le\|A\|_1\,3^{|Z|}\,(2/u)^j .$$
--
--   This is the first estimate of Section 9.3 (with $B_Q=|Z|$). It controls the polynomial $G_A(x)=Q(x)\sum_{j\le N_T}\mathsf g_j(x-u)^j$ that approximates the annihilator $A(\lambda(x))$ near $x=u$ while carrying the prescribed zeros of $Q$.
--
--   **Formalization Note.** $\mathsf g_j$ is defined as the $j$-th coefficient of the formal power series of $\widetilde A(u+w)\big/\bigl((u+w+n)^{\deg A}Q(u+w)\bigr)$ in $w$, where $\widetilde A(x)=\sum_iA_i(x-n)^i(x+n)^{\deg A-i}$, so that $A(\lambda(x))=\widetilde A(x)/(x+n)^{\deg A}$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.3, first bound in 'Approximating the annihilator with prescribed zeros'. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AnnihilatorApprox.lean#L223-L272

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

namespace SymBoolFunc

open Polynomial Finset Metric

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem norm_annCoeff_le (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) (j : ℕ) :
    ‖rationalCoeff (annNum A n u) (annDen A n u Z) j‖ ≤
      coeffL1Norm A * 3 ^ Multiset.card Z * (2 / u) ^ j := by sorry

end Bounds

end SymBoolFunc
