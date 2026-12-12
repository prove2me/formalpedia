-- Prove2me | Theorems.hex_53.hex_89.Thm_SymBoolFunc_defect_pairing_bound
-- name    : SymBoolFunc.defect_pairing_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:32.194623+00:00
-- url     : https://prove2.me/theorems/53899792-1e77-5cca-82b0-3e3f6b74b52b
-- title:
--   Step 4 of Lemma 8.1: bound on the pairing of a test with the filtered defects
-- statement:
--   **Setting.** $\Lambda_*$ is a real parameter and $n\ge1$ an integer; $\ell=\log(n+3)$, $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $M=\lfloor\sqrt{n/r}\rfloor$, $R=r/M$ and $\Lambda=R/\ell$. A *standing configuration* $S$ is a nonconstant profile $F:\{0,\dots,n\}\to\{0,1\}$ of degree deficit at least $r$, with sign word $Z_k=2F(k)-1$ for $0\le k\le n$ (and $Z_k=0$ for other integers $k$). *Central data* $C$ (the conclusion of Theorem 4.1) consist of a two-sided rational sequence $y$ whose minimal polynomial $P\in\mathbb Q[z]$ has degree $d$ with $1\le d\le C_dM^2\ell$, and which agrees with $Z$ on a centered block of length at least $u_0=c_1M^2R$. A *working block* $W$ is an integer $t$ with $2t<n$ such that $y_k=Z_k$ for all $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$; we put $\kappa=u/n$, $\sigma=128\kappa$, $w=u/u_0$ and $q_t=t/(n-t)$.
--
--   For a polynomial $f\in\mathbb C[x]$ and a sequence $a$, the test pairing is $\langle f,a\rangle=\sum_{k=0}^n(-1)^k\binom nk f(n-2k)\,a_k$, the generating function of $f$ is $\mathcal S_f(z)=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)z^k$, and its binomial transform is $(\mathcal Bf)(x)=\sum_{k=0}^n\binom nk\bigl(\tfrac{n-x}{2n}\bigr)^k\bigl(\tfrac{n+x}{2n}\bigr)^{n-k}f(n-2k)$.
--
--   **Statement.** Let $W$ be a working block with $t\ge1$ (only $t$, $u=n-2t$, $\kappa$ and $q_t$ enter). Let $E:\mathbb Z\to\mathbb C$ be any sequence, $f\in\mathbb C[x]$, $D\in\mathbb N$ and $x_0,\Gamma,H_0\in\mathbb R$. Assume:
--   1. $\deg\mathcal Bf\le D$;
--   2. $0<x_0\le n$ and $D\le x_0^2/(2n)$;
--   3. $|(\mathcal Bf)(x)|\le\Gamma$ for all complex $|x|\le x_0$;
--   4. the three weighted sums (6.9) are bounded:
--   $$\sum_{k=0}^{t}q_t^{\,t-k}|E_k|,\quad\sum_{k=n-t}^{n}q_t^{\,k-(n-t)}|E_k|,\quad\sum_{t<k<n-t}(q_t^{-1})^{\,n-t-k}|E_k|\ \le\ \frac{e^{H_0}}{\kappa}.$$
--
--   Then
--   $$|\langle f,E\rangle|\le3\,(n+1)\binom nt\,\Gamma\max\Bigl(1,\frac u{x_0}\Bigr)^{D}\cdot\frac{e^{H_0}}{\kappa}.$$
--
--   This is the defect-pairing estimate (8.14) of Step 4 in the proof of Lemma 8.1, before the binomial factor is replaced using (8.13); there $E$ is the sequence of filtered defects, whose weighted sums are controlled by Proposition 6.7(d).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, Step 4 of the proof of Lemma 8.1 (equations (8.12) and (8.14)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCountPairing.lean#L389-L443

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem defect_pairing_bound (W : WorkingBlock C) {E : ℤ → ℂ} {f : ℂ[X]} {D : ℕ}
    {x₀ Γ H₀ : ℝ} (ht1 : 1 ≤ W.t) (hfdeg : (binTransform n f).natDegree ≤ D) (hx₀ : 0 < x₀)
    (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n))
    (hΓ : ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖(binTransform n f).eval x‖ ≤ Γ)
    (hd1 : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd2 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd3 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa) :
    ‖testPairing n f E‖ ≤ 3 * ((n + 1) * n.choose W.t *
      (Γ * max 1 (((n - 2 * W.t : ℕ) : ℝ) / x₀) ^ D)) * (Real.exp H₀ / W.kappa) := by sorry

end SymBoolFunc
