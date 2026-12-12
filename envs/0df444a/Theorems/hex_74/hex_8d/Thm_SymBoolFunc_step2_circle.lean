-- Prove2me | Theorems.hex_74.hex_8d.Thm_SymBoolFunc_step2_circle
-- name    : SymBoolFunc.step2_circle
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:42.379782+00:00
-- url     : https://prove2.me/theorems/748d0d11-635f-5bbb-90dc-e80aade532f3
-- title:
--   Step 2 of Theorem 9.2: the comparison generating function on $|z|=q_t$
-- statement:
--   Let $n,t$ be integers with $t\ge1$, $2t<n$, and put $u=n-2t$, assumed to satisfy $1\le u\le n/128$; let $q_t=t/(n-t)$, $x(z)=n(1+z)/(1-z)$ and $\lambda(x)=(x-n)/(x+n)$. Let $A,H,G,f,f_A$ be complex polynomials with $\mathcal Bf=H$ and $\mathcal Bf_A=GH$, where $\mathcal B$ is the binomial transform, and let $\mathcal S_g(z)=\sum_{k=0}^n(-1)^k\binom nkg(n-2k)z^k$ denote the generating polynomial of a test $g$. Let $H_A\ge0$, $V_H$, $M_0$, $\varepsilon$, $\varsigma$ be real and $D\ge0$ an integer such that
--   1. $|A(z)|\le H_A$ for $|z|\le1$;
--   2. $|H(x)|\le V_H$ for $|x|\le16u$;
--   3. $|G(x)H(x)|\le M_0$ for $|x|\le15u$, and $H_AV_H\le M_0$;
--   4. $|A(\lambda(x))-G(x)|\le\varepsilon$ for $|x-u|\le\varsigma$, where $0\le\varsigma\le u/8$;
--   5. $\deg H\le D$, $\deg(GH)\le D$, and $D\le(15u)^2/(2n)$.
--
--   Then for every $z$ with $|z|=q_t$,
--   $$\bigl|A(z)\mathcal S_f(z)-\mathcal S_{f_A}(z)\bigr|\le(1+q_t)^n\Bigl(\varepsilon V_H+2M_0\bigl(e^{-\varsigma^2/(4n)}+e^{-50n(u/n)^2}\bigr)\Bigr).$$
--
--   This is the three-case circle estimate of Step 2 of Theorem 9.2 for the generating polynomial $\sum_k(\gamma^A_k-\gamma'_k)z^k=(A(z)-G_A(x(z)))(1-z)^nH_\psi(x(z))$; with Cauchy's estimate and (7.4) it yields (9.11).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 2 of the proof of Theorem 9.2 (bound on the circle $|z|=q_t$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointTools.lean#L458-L586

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

theorem step2_circle {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n)
    (hu128 : ((n - 2 * t : ℕ) : ℝ) ≤ n / 128) {A H G : ℂ[X]} {f fA : ℂ[X]}
    (hf : binTransform n f = H) (hfA : binTransform n fA = G * H)
    {HA VH M0 ε ς : ℝ} {D : ℕ}
    (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z‖ ≤ HA) (hHA : 0 ≤ HA)
    (hH : ∀ x : ℂ, ‖x‖ ≤ 16 * ((n - 2 * t : ℕ) : ℝ) → ‖H.eval x‖ ≤ VH)
    (hGH : ∀ x : ℂ, ‖x‖ ≤ 15 * ((n - 2 * t : ℕ) : ℝ) → ‖(G * H).eval x‖ ≤ M0)
    (hM0 : HA * VH ≤ M0)
    (hT : ∀ x : ℂ, ‖x - ((n - 2 * t : ℕ) : ℝ)‖ ≤ ς →
      ‖A.eval (lamCoord n x) - G.eval x‖ ≤ ε)
    (hς0 : 0 ≤ ς) (hς : ς ≤ ((n - 2 * t : ℕ) : ℝ) / 8)
    (hdH : H.natDegree ≤ D) (hdGH : (G * H).natDegree ≤ D)
    (hD : (D : ℝ) ≤ (15 * ((n - 2 * t : ℕ) : ℝ)) ^ 2 / (2 * n)) (hu1 : 1 ≤ n - 2 * t) :
    ∀ z : ℂ, ‖z‖ = (t : ℝ) / (n - t) →
      ‖(A * testGF n f - testGF n fA).eval z‖ ≤ (1 + (t : ℝ) / (n - t)) ^ n *
        (ε * VH + 2 * M0 * (Real.exp (-(ς ^ 2 / (4 * n))) +
          Real.exp (-(50 * n * (((n - 2 * t : ℕ) : ℝ) / n) ^ 2)))) := by sorry

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc
