-- Prove2me | Theorems.hex_af.hex_1d.Thm_SymBoolFunc_step4_circle
-- name    : SymBoolFunc.step4_circle
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:43.71026+00:00
-- url     : https://prove2.me/theorems/af1d3c87-bc12-5149-91b9-ca587e602029
-- title:
--   Step 4 of Theorem 9.2: $\mathcal S_{f_A}$ on the circle $|z|=1/q_t$
-- statement:
--   Let $n,t$ be integers with $t\ge1$, $2t<n$, and put $u=n-2t$, assumed to satisfy $1\le u\le n/128$; let $q_t=t/(n-t)$. Let $G,H,f_A$ be complex polynomials with $\mathcal Bf_A=GH$, where $\mathcal B$ is the binomial transform, and let $\mathcal S_{f_A}(z)=\sum_{k=0}^n(-1)^k\binom nkf_A(n-2k)z^k$. Let $M_0$ be real and $D,\beta,k\ge0$ integers with $\beta=2k$, such that
--   1. $|G(x)H(x)|\le M_0$ for $|x|\le15u$;
--   2. $(x+u)^\beta$ divides $GH$;
--   3. $\deg(GH)\le D\le(15u)^2/(2n)$.
--
--   Then for every $z$ with $|z|=1/q_t$,
--   $$\bigl|\mathcal S_{f_A}(z)\bigr|\le(1+q_t^{-1})^n\,M_0\Bigl(\Bigl(\frac{k}{u^2/(4n)}\Bigr)^k+e^{-u^2/(4n)}+e^{-50n(u/n)^2}\Bigr).$$
--
--   This is the three-case circle estimate of Step 4 of Theorem 9.2: the zero of order $\beta$ of the transform at $x=-u$, the coordinate of $-1/q_t$, makes the test coefficients small near the opposite end $n-t$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 4 of the proof of Theorem 9.2 (bound on the circle $|z|=1/q_t$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointTools.lean#L588-L696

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

theorem step4_circle {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n)
    (hu128 : ((n - 2 * t : ℕ) : ℝ) ≤ n / 128) {G H fA : ℂ[X]}
    (hfA : binTransform n fA = G * H) {M0 : ℝ} {D β k : ℕ} (hβ : β = 2 * k)
    (hGH : ∀ x : ℂ, ‖x‖ ≤ 15 * ((n - 2 * t : ℕ) : ℝ) → ‖(G * H).eval x‖ ≤ M0)
    (hdvd : (X + C ((((n - 2 * t : ℕ) : ℝ)) : ℂ)) ^ β ∣ G * H)
    (hdGH : (G * H).natDegree ≤ D)
    (hD : (D : ℝ) ≤ (15 * ((n - 2 * t : ℕ) : ℝ)) ^ 2 / (2 * n)) (hu1 : 1 ≤ n - 2 * t) :
    ∀ z : ℂ, ‖z‖ = ((t : ℝ) / (n - t))⁻¹ →
      ‖(testGF n fA).eval z‖ ≤ (1 + ((t : ℝ) / (n - t))⁻¹) ^ n * M0 *
        (((k : ℝ) / (((n - 2 * t : ℕ) : ℝ) ^ 2 / (4 * n))) ^ k +
          Real.exp (-(((n - 2 * t : ℕ) : ℝ) ^ 2 / (4 * n))) +
          Real.exp (-(50 * n * (((n - 2 * t : ℕ) : ℝ) / n) ^ 2))) := by sorry

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc
