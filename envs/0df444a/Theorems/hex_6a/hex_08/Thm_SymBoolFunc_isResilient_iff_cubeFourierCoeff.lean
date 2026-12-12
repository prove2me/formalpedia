-- Prove2me | Theorems.hex_6a.hex_08.Thm_SymBoolFunc_isResilient_iff_cubeFourierCoeff
-- name    : SymBoolFunc.isResilient_iff_cubeFourierCoeff
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:20.257307+00:00
-- url     : https://prove2.me/theorems/6a088a1b-8ef0-53fd-93f7-3a27e03234d0
-- title:
--   $t$-resilience is the vanishing of all Fourier coefficients of order at most $t$
-- statement:
--   Identify a point of $\{0,1\}^n$ with the set $V\subseteq[n]$ of its coordinates equal to one. For $u:\{0,1\}^n\to\mathbb R$ and $S\subseteq[n]$ let
--   $$\widehat u(S)=2^{-n}\sum_{V\subseteq[n]}u(V)\,(-1)^{|S\cap V|}$$
--   be its Fourier coefficient. Call $u$ *$t$-resilient* if it stays balanced after any $t$ of its inputs are fixed: for every $S\subseteq[n]$ with $|S|=t$ and every $a\subseteq S$,
--   $$\sum_{V\subseteq[n]:\ V\cap S=a}u(V)=0 .$$
--   Let $t\le n$. Then $u$ is $t$-resilient if and only if
--   $$\widehat u(S)=0\qquad\text{for every }S\subseteq[n]\text{ with }|S|\le t .$$
--
--   This is the Fourier characterization of resilience stated before Corollary 1.4, and is used to deduce Corollary 1.4 (resilient symmetric functions are $\pm$parity) from Theorem 1.2.
--
--   **Formalization Note.** Points of the cube are `Finset (Fin n)`; resilience is `IsResilient`, which quantifies over sets of size exactly $t$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 1.2, characterization of $t$-resilience preceding Corollary 1.4; used in its proof. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ResilientFunctions.lean#L80-L127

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
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Definitions.hex_05.hex_1d.Def_SymBoolFunc_BooleanFourier
import Definitions.hex_64.hex_30.Def_SymBoolFunc_ResilientFunctions

namespace SymBoolFunc

open Finset

variable {n : ℕ}

theorem isResilient_iff_cubeFourierCoeff {t : ℕ} (ht : t ≤ n) (u : Cube n → ℝ) :
    IsResilient t u ↔ ∀ S : Cube n, S.card ≤ t → cubeFourierCoeff u S = 0 := by sorry

end SymBoolFunc
