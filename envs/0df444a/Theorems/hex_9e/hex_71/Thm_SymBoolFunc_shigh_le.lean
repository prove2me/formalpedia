-- Prove2me | Theorems.hex_9e.hex_71.Thm_SymBoolFunc_shigh_le
-- name    : SymBoolFunc.shigh_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:57.502716+00:00
-- url     : https://prove2.me/theorems/9e7108ad-d814-525f-95e0-002cc69bbdc7
-- title:
--   Weighted defects strictly between $t$ and $\bar n$
-- statement:
--   Let $W$ be a working block for central data of a standing profile on $0,\dots,n$, with $t$, $u=n-2t$, $\kappa=u/n$, $q_t=t/(n-t)$ and $\bar n=\lfloor n/2\rfloor$. Let $E:\mathbb Z\to\mathbb C$ and $H_0\in\mathbb R$ satisfy
--   1. $|E_{n-t-s}|\le e^{H_0-64\kappa s}$ for every integer $1\le s<u$;
--   2. $q_t>0$ and $q_t^{-1}\le e^{2.01\kappa}$.
--
--   Then
--   $$\sum_{t<k\le\bar n}q_t^{-(k-t)}|E_k|\le n\,e^{H_0}.$$
--
--   In Step 2 of Theorem 9.2 the comparison coefficients (9.11) are summed against $|E_k|$; for $t<k\le\bar n$ the growth $q_t^{t-k}$ is beaten by the envelope (6.8) of the filtered defects, and this lemma records the resulting bound.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 2 of the proof of Theorem 9.2 (the range $t<k\le\bar n$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L1062-L1113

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

theorem shigh_le (W : WorkingBlock C) {E : ℤ → ℂ} {H₀ : ℝ}
    (hEc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    (hqinv : W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa)) (hq0 : 0 < W.qt) :
    ∑ k ∈ Ioc W.t (n / 2), W.qt⁻¹ ^ (k - W.t) * ‖E k‖ ≤ n * Real.exp H₀ := by sorry

end SymBoolFunc
