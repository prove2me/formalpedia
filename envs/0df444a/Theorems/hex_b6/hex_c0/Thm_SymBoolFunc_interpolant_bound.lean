-- Prove2me | Theorems.hex_b6.hex_c0.Thm_SymBoolFunc_interpolant_bound
-- name    : SymBoolFunc.interpolant_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:52.139267+00:00
-- url     : https://prove2.me/theorems/b6c0b0ea-26b0-561e-bb7c-fe4bddf8c8a5
-- title:
--   Step 3 of Lemma 8.1: the interpolant bound (8.11) for $G=\mathcal D^\sharp\Omega_{\rm out}\varpi$
-- statement:
--   **Setting.** $\Lambda_*$ is a real parameter and $n\ge1$ an integer; $\ell=\log(n+3)$, $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $M=\lfloor\sqrt{n/r}\rfloor$, $R=r/M$ and $\Lambda=R/\ell$. A *standing configuration* $S$ is a nonconstant profile $F:\{0,\dots,n\}\to\{0,1\}$ of degree deficit at least $r$, with sign word $Z_k=2F(k)-1$ for $0\le k\le n$ (and $Z_k=0$ for other integers $k$). *Central data* $C$ (the conclusion of Theorem 4.1) consist of a two-sided rational sequence $y$ whose minimal polynomial $P\in\mathbb Q[z]$ has degree $d$ with $1\le d\le C_dM^2\ell$, and which agrees with $Z$ on a centered block of length at least $u_0=c_1M^2R$. A *working block* $W$ is an integer $t$ with $2t<n$ such that $y_k=Z_k$ for all $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$; we put $\kappa=u/n$, $\sigma=128\kappa$, $w=u/u_0$ and $q_t=t/(n-t)$.
--
--   For a nonzero $\lambda\in\mathbb C$ write $\zeta_\lambda=\log(-\lambda)$ (principal branch, $\operatorname{Im}\zeta_\lambda\in(-\pi,\pi]$), so that $\lambda=-e^{\zeta_\lambda}$; the *angle* of $\lambda$ is $|\operatorname{Im}\zeta_\lambda|=|\arg(-\lambda)|$ and its *drift* is $|\operatorname{Re}\zeta_\lambda|=|\log|\lambda||$. The *coordinate* of $\lambda$ is $x_\lambda=n(1+\lambda)/(1-\lambda)$, and $\varphi(\zeta)=x_{-e^\zeta}=n(1-e^\zeta)/(1+e^\zeta)$ is the coordinate map. $\mathcal F$ is a filter at threshold $\eta$ (Definition 6.2; this presupposes $u\le n/128$ and $0<\eta\le\sigma/8$): the *removed* roots $\lambda_1,\dots,\lambda_K$ are the roots of $P$ of drift $>\eta$, listed with multiplicity, moved to pairwise distinct poles $\mu_i=-e^{\tau_i+i\operatorname{Im}\zeta_{\lambda_i}}$ with $\max(2|\rho_i|,\sigma)\le\tau_i\le2\max(2|\rho_i|,\sigma)$, where $|\rho_i|$ is the drift of $\lambda_i$; $\mathcal C(z)=\prod_i(1-z/\lambda_i)$, $\mathcal D(z)=\prod_i(1-z/\mu_i)$, $\mathcal C^\sharp(x)=\prod_i\frac{x-x_{\lambda_i}}{n-x_{\lambda_i}}$ and $\mathcal D^\sharp(x)=\prod_i\frac{x-x_{\mu_i}}{n-x_{\mu_i}}$. The *retained* roots are the distinct roots of $P$ of drift at most $\eta$; $P_{\rm ret}=\prod_{\lambda\text{ retained}}(z-\lambda)^{m_\lambda}$ is the retained factor ($m_\lambda$ the multiplicity in $P$), $v$ is the retained recurrence of Lemma 6.3(c), and $E_k=X_k-v_k$ are the filtered defects, where $X_k=\sum_{j}\phi_jZ_{k+j}$ is the filtered word. $R$ denotes the rectangle with corners $-\eta-i\theta$ and $\eta+i\theta$, and $\partial R$ its boundary. For a multiset $\mathcal N$ of complex numbers let $\Omega_{\mathcal N}(x)=\prod_{a\in\mathcal N}(x-x_a)$, and let $U_N(x)=(x-n)^N(x+n)^{n-N}/(2n)^n$.
--
--   **Statement.** Assume $n>0$, $\theta>0$ and $\eta+\theta\le1/16$. Let $\mathcal N_{\rm in},\mathcal N_{\rm out}$ be multisets of nonzero complex numbers such that every $a\in\mathcal N_{\rm in}$ has $\zeta_a$ in the open rectangle ($|\operatorname{Re}\zeta_a|<\eta$, $|\operatorname{Im}\zeta_a|<\theta$), and every $a\in\mathcal N_{\rm out}$ has $\zeta_a$ outside the closed rectangle and $|\zeta_a|\le1/8$. Write $\Omega_{\rm in}=\Omega_{\mathcal N_{\rm in}}$, $\Omega_{\rm out}=\Omega_{\mathcal N_{\rm out}}$, $\Omega=\Omega_{\mathcal N_{\rm in}+\mathcal N_{\rm out}}$. Let $N\le n$, and let $\varpi,W_p\in\mathbb C[x]$ satisfy
--   $$U_N=\varpi\,\mathcal C^\sharp\,\Omega_{\rm out}+\Omega_{\rm in}W_p,\qquad\deg\varpi<|\mathcal N_{\rm in}|.$$
--   Let $x_0\ge n(\eta+\theta)$ and $R_b\ge0$ be such that for all $\zeta\in\partial R$ and all $|x|=x_0$,
--   $$|\mathcal D^\sharp(x)\,\Omega(x)|\le R_b\,|\mathcal C^\sharp(\varphi(\zeta))\,\Omega(\varphi(\zeta))|.$$
--   Then for every complex $|x|\le x_0$,
--   $$\bigl|(\mathcal D^\sharp\,\Omega_{\rm out}\,\varpi)(x)\bigr|\le2R_b\,e^{|N-n/2|\,\eta}\,\bigl(2\cos(\theta/2)\bigr)^{-n}.$$
--
--   This combines Hermite's exterior formula (8.8) on the contour $\Gamma=\varphi(\partial R)$ with the maximum principle, the bound on $U_N$ on $\Gamma$, and the product estimate (8.10) (in the form of the ratio hypothesis); it is the interpolant bound (8.11) of Step 3 in the proof of Lemma 8.1, with $N=\bar n+j$ and $G_j=\mathcal D^\sharp\Omega_{\rm out}\varpi$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, Step 3 of the proof of Lemma 8.1 (equations (8.8) and (8.11)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCountContour.lean#L211-L351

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

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem interpolant_bound (F : FilterData C W η) (hn : 0 < n) {θ x₀ Rb : ℝ} (hθ0 : 0 < θ)
    (hηθ : η + θ ≤ 1 / 16) {Nin Nout : Multiset ℂ}
    (hin : ∀ a ∈ Nin, a ≠ 0 ∧ InRect ⟨-η, -θ⟩ ⟨η, θ⟩ (rootZeta a))
    (hout : ∀ a ∈ Nout, a ≠ 0 ∧ rootZeta a ∉ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩ ∧ ‖rootZeta a‖ ≤ 1 / 8)
    {N : ℕ} (hN : N ≤ n) {ϖ Wp : ℂ[X]}
    (hherm : powTestPoly n N = ϖ * (F.Csharp * rootProd (Nout.map (xCoord n))) +
      rootProd (Nin.map (xCoord n)) * Wp)
    (hϖ : ϖ.natDegree < Multiset.card Nin) (hx₀ : n * (η + θ) ≤ x₀) (hRb : 0 ≤ Rb)
    (hratio : ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩, ∀ x : ℂ, ‖x‖ = x₀ →
      ‖F.Dsharp.eval x * (rootProd ((Nin + Nout).map (xCoord n))).eval x‖ ≤
        Rb * ‖F.Csharp.eval (coordMap n ζ) *
          (rootProd ((Nin + Nout).map (xCoord n))).eval (coordMap n ζ)‖) :
    ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖(F.Dsharp * rootProd (Nout.map (xCoord n)) * ϖ).eval x‖ ≤
      2 * Rb * (Real.exp (|(N : ℝ) - n / 2| * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹) := by sorry

end SymBoolFunc
