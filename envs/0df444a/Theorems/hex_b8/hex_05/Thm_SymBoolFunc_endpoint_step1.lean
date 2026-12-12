-- Prove2me | Theorems.hex_b8.hex_05.Thm_SymBoolFunc_endpoint_step1
-- name    : SymBoolFunc.endpoint_step1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:15.856176+00:00
-- url     : https://prove2.me/theorems/b80525c0-8c25-5b1f-aefb-fc0d20af3b57
-- title:
--   Step 1 of Theorem 9.2 (the main term)
-- statement:
--   Throughout, $S$ is a standing profile (a nonconstant Boolean profile on $0,\dots,n$ with deficit at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$), $C$ is central-recurrence data (a rational two-sided sequence $y$ with minimal polynomial $P$ of degree $d$, Theorem 4.1), and $W$ is a working block: an integer $0\le t<n/2$ with $y_k=Z_k$ for $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$ (hypothesis (W)). Write $\bar n=\lfloor n/2\rfloor$, $\kappa=u/n$, $S=u^2/n$, $w=u/u_0$, $q_t=t/(n-t)$, $\mathfrak e=Z_t-y_t$, and $\alpha_t$ for the defect angle, $(2\cos(\alpha_t/2))^n=\binom nt$. $F$ is a filter at threshold $\eta$ (Definition 6.2; it includes $u\le n/128$), with filtered word $X$, retained recurrence $v$, filtered defects $E=X-v$, number $K$ of removed roots, retained factor $P_{\rm ret}$ of $P$, and polynomial $\mathcal D^\sharp$. $A=\sum_{i=0}^{d_A}A_iz^i$ is a short integer annihilator of $y$ (Lemma 5.1: $P\mid A$, $d_A<2d$, $A_0\ne0$, $\|A\|_1\le 8d^2$), viewed as a complex polynomial, with $\|A\|_1=\sum_i|A_i|$. Let $m\ge1$ be an integer; $f(x)=\psi_{m,q_t}\bigl((x-u)/2\bigr)$ is the endpoint test of Section 9.2, where $\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a$, and $V_H=\bigl(24(1+(1-q_t)\cdot 8.5u/m)\bigr)^m$. Let $\ell=\log(n+3)$. Assume
--   1. $t\ge1$ and $t+\deg A<\bar n$;
--   2. $q_t^{-1}\le e^{2.01\kappa}$;
--   3. $|X_k|\le e^\ell$ for $0\le k\le n$;
--   4. for some real $H_0$: $|E_{n-t-s}|\le e^{H_0-64\kappa s}$ for $1\le s<u$;
--   5. $E_t=\mathfrak e+\omega$ with $|\omega|\le e^{H_0-64S}$.
--
--   Then, with $\gamma^A_k=[z^k]\bigl(A(z)\mathcal S_f(z)\bigr)$ the convolved vector (9.6),
--   $$\Bigl|\sum_{k=0}^{\bar n}\gamma^A_kE_k-(-1)^t\binom ntA_0\mathfrak e\Bigr|\le\binom nt\Bigl(\frac{q_t^{(m+2)/2}}{1-q_t}\|A\|_1e^{\ell}+\|A\|_1e^{H_0-32S}+\bar n\,V_H\,e^{1.005S}\,\|A\|_1e^{H_0-32S}\Bigr).$$
--
--   This is the main-term estimate (9.10): convolution with the annihilator removes the unknown recurrence on the left half and leaves $(-1)^t\binom ntA_0\mathfrak e$, a nonzero integer multiple of $\binom nt$.
--
--   **Formalization Note.** The threshold $\eta$ of the filter is arbitrary here (no admissibility is assumed).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 1 of the proof of Theorem 9.2 (equations (9.9)-(9.10)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L104-L251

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

theorem endpoint_step1 (F : FilterData C W η) (A : ShortAnnihilator C) {m : ℕ} (hm1 : 1 ≤ m)
    (ht1 : 1 ≤ W.t) (hnb : W.t + A.Ac.natDegree < n / 2)
    (hqinv : W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa))
    (hXb : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n)) {H₀ : ℝ}
    (hEc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    {ω : ℂ} (hEt : F.E W.t = W.e + ω) (hωt : ‖ω‖ ≤ Real.exp (H₀ - 64 * W.bigS)) :
    ‖∑ k ∈ range (n / 2 + 1),
        (A.Ac * testGF n (endpointTest m W.qt ((n - 2 * W.t : ℕ) : ℝ))).coeff k *
        F.E k - (-1) ^ W.t * (n.choose W.t : ℝ) * (A.Ac.coeff 0 * W.e)‖ ≤
      (n.choose W.t : ℝ) * (W.qt ^ (((m : ℝ) + 2) / 2) / (1 - W.qt) *
        (coeffL1Norm A.Ac * Real.exp (ellOf n)) +
        coeffL1Norm A.Ac * Real.exp (H₀ - 32 * W.bigS) +
        ((n / 2 : ℕ) : ℝ) * ((24 * (1 + (1 - W.qt) * (17 / 2 * ((n - 2 * W.t : ℕ) : ℝ)) / m)) ^ m *
          Real.exp (1.005 * W.bigS)) * (coeffL1Norm A.Ac * Real.exp (H₀ - 32 * W.bigS))) := by sorry

end SymBoolFunc
