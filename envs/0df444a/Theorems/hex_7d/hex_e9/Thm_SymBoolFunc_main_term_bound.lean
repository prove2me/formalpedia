-- Prove2me | Theorems.hex_7d.hex_e9.Thm_SymBoolFunc_main_term_bound
-- name    : SymBoolFunc.main_term_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:16.054372+00:00
-- url     : https://prove2.me/theorems/7de9c06a-8f92-5bf7-8ad4-a7371eca9ff8
-- title:
--   Step 1 of Theorem 9.2, abstract form: the main term
-- statement:
--   Let $n,t,N$ be nonnegative integers and $A=\sum_iA_iz^i$, $T=\sum_lT_lz^l$ complex polynomials with $t+\deg A<N\le n$; write $\|A\|_1=\sum_i|A_i|$. Let $X,v,E:\mathbb Z\to\mathbb C$ with $E_k=X_k-v_k$ for all $k$, and suppose $A$ annihilates $v$: $\sum_{i=0}^{\deg A}A_iv_{l+i}=0$ for every $l\in\mathbb Z$. Let $e,\omega\in\mathbb C$ and $\bar X,\delta,B,L_T,V_T\in\mathbb R$ satisfy
--   1. $|X_k|\le\bar X$ for $0\le k\le n$, and $\bar X\ge0$;
--   2. $E_t=e+\omega$ with $|\omega|\le\delta$, and $\delta\ge0$;
--   3. $|E_k|\le\delta$ for $t<k\le N$;
--   4. $\sum_{0\le l<t}|T_l|\le B\,L_T$;
--   5. $T_t=(-1)^tB$ with $B\ge0$;
--   6. $|T_l|\le B\,V_T$ for $t<l\le N$, and $V_T\ge0$.
--
--   Then
--   $$\Bigl|\sum_{k=0}^N[z^k](AT)\,E_k-(-1)^tB\,A_0e\Bigr|\le B\bigl(L_T\|A\|_1\bar X+\|A\|_1\delta+N\,V_T\|A\|_1\delta\bigr).$$
--
--   With $T=\mathcal S_f$ the generating polynomial of the endpoint test, $B=\binom nt$ and $N=\bar n$, the coefficients $[z^k](AT)$ are the convolved vector $\gamma^A_k$ of (9.6), and this is the estimate (9.10) of Step 1: the annihilator removes the unknown recurrence and leaves the defect $A_0\mathfrak e$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 1 of the proof of Theorem 9.2 (equations (9.9)-(9.10)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointTools.lean#L202-L315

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

namespace SymBoolFunc

open Polynomial Finset Metric

theorem main_term_bound {n t N : ℕ} {A T : ℂ[X]} {E X v : ℤ → ℂ} {e ω : ℂ}
    {Xb δ B Tl Vh : ℝ} (htN : t + A.natDegree < N) (hNn : N ≤ n)
    (hE : ∀ k, E k = X k - v k)
    (hv : ∀ l : ℤ, ∑ i ∈ range (A.natDegree + 1), A.coeff i * v (l + i) = 0)
    (hX : ∀ k : ℕ, k ≤ n → ‖X k‖ ≤ Xb)
    (hEt : E t = e + ω) (hω : ‖ω‖ ≤ δ) (hδ : 0 ≤ δ)
    (hEmid : ∀ k : ℕ, t < k → k ≤ N → ‖E k‖ ≤ δ)
    (hTlow : ∑ l ∈ range t, ‖T.coeff l‖ ≤ B * Tl)
    (hTt : T.coeff t = (-1) ^ t * B) (hB : 0 ≤ B)
    (hThigh : ∀ l, t < l → l ≤ N → ‖T.coeff l‖ ≤ B * Vh) (hVh : 0 ≤ Vh) (hXb : 0 ≤ Xb) :
    ‖∑ k ∈ range (N + 1), (A * T).coeff k * E k - (-1) ^ t * B * (A.coeff 0 * e)‖ ≤
      B * (Tl * (coeffL1Norm A * Xb) + coeffL1Norm A * δ + N * Vh * (coeffL1Norm A * δ)) := by sorry

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc
