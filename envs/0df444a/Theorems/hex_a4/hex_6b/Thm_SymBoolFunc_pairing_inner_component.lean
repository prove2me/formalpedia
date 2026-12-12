-- Prove2me | Theorems.hex_a4.hex_6b.Thm_SymBoolFunc_pairing_inner_component
-- name    : SymBoolFunc.pairing_inner_component
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:43.602641+00:00
-- url     : https://prove2.me/theorems/a46b80a8-421c-502d-95e7-cdc68a544e10
-- title:
--   Step 2 of Lemma 8.1: the test pairing with $v$ recovers the inner component of $y$
-- statement:
--   **Setting.** $\Lambda_*$ is a real parameter and $n\ge1$ an integer; $\ell=\log(n+3)$, $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $M=\lfloor\sqrt{n/r}\rfloor$, $R=r/M$ and $\Lambda=R/\ell$. A *standing configuration* $S$ is a nonconstant profile $F:\{0,\dots,n\}\to\{0,1\}$ of degree deficit at least $r$, with sign word $Z_k=2F(k)-1$ for $0\le k\le n$ (and $Z_k=0$ for other integers $k$). *Central data* $C$ (the conclusion of Theorem 4.1) consist of a two-sided rational sequence $y$ whose minimal polynomial $P\in\mathbb Q[z]$ has degree $d$ with $1\le d\le C_dM^2\ell$, and which agrees with $Z$ on a centered block of length at least $u_0=c_1M^2R$. A *working block* $W$ is an integer $t$ with $2t<n$ such that $y_k=Z_k$ for all $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$; we put $\kappa=u/n$, $\sigma=128\kappa$, $w=u/u_0$ and $q_t=t/(n-t)$.
--
--   For a nonzero $\lambda\in\mathbb C$ write $\zeta_\lambda=\log(-\lambda)$ (principal branch, $\operatorname{Im}\zeta_\lambda\in(-\pi,\pi]$), so that $\lambda=-e^{\zeta_\lambda}$; the *angle* of $\lambda$ is $|\operatorname{Im}\zeta_\lambda|=|\arg(-\lambda)|$ and its *drift* is $|\operatorname{Re}\zeta_\lambda|=|\log|\lambda||$. The *coordinate* of $\lambda$ is $x_\lambda=n(1+\lambda)/(1-\lambda)$, and $\varphi(\zeta)=x_{-e^\zeta}=n(1-e^\zeta)/(1+e^\zeta)$ is the coordinate map. $\mathcal F$ is a filter at threshold $\eta$ (Definition 6.2; this presupposes $u\le n/128$ and $0<\eta\le\sigma/8$): the *removed* roots $\lambda_1,\dots,\lambda_K$ are the roots of $P$ of drift $>\eta$, listed with multiplicity, moved to pairwise distinct poles $\mu_i=-e^{\tau_i+i\operatorname{Im}\zeta_{\lambda_i}}$ with $\max(2|\rho_i|,\sigma)\le\tau_i\le2\max(2|\rho_i|,\sigma)$, where $|\rho_i|$ is the drift of $\lambda_i$; $\mathcal C(z)=\prod_i(1-z/\lambda_i)$, $\mathcal D(z)=\prod_i(1-z/\mu_i)$, $\mathcal C^\sharp(x)=\prod_i\frac{x-x_{\lambda_i}}{n-x_{\lambda_i}}$ and $\mathcal D^\sharp(x)=\prod_i\frac{x-x_{\mu_i}}{n-x_{\mu_i}}$. The *retained* roots are the distinct roots of $P$ of drift at most $\eta$; $P_{\rm ret}=\prod_{\lambda\text{ retained}}(z-\lambda)^{m_\lambda}$ is the retained factor ($m_\lambda$ the multiplicity in $P$), $v$ is the retained recurrence of Lemma 6.3(c), and $E_k=X_k-v_k$ are the filtered defects, where $X_k=\sum_{j}\phi_jZ_{k+j}$ is the filtered word.
--
--   For a polynomial $f\in\mathbb C[x]$ and a sequence $a$, the test pairing is $\langle f,a\rangle=\sum_{k=0}^n(-1)^k\binom nk f(n-2k)\,a_k$, the generating function of $f$ is $\mathcal S_f(z)=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)z^k$, and its binomial transform is $(\mathcal Bf)(x)=\sum_{k=0}^n\binom nk\bigl(\tfrac{n-x}{2n}\bigr)^k\bigl(\tfrac{n+x}{2n}\bigr)^{n-k}f(n-2k)$. For a finite set $\mathcal Z$ of complex numbers, $y_{\mathcal Z}$ denotes the component of $y$ on the roots of $P$ lying in $\mathcal Z$, and $v_{\mathcal Z}$ the component of $v$ on the roots of $P_{\rm ret}$ lying in $\mathcal Z$ (Section 3.3).
--
--   **Statement.** Let $f\in\mathbb C[x]$, $N\in\mathbb N$, and let $\mathcal Z_{\rm in}\subseteq\mathcal Z_\alpha$ be finite sets with $\mathcal Z_\alpha$ contained in the set of retained roots. Assume:
--   1. for every $a\in\mathcal Z_{\rm in}$, $(z-a)^{m_a}$ divides $\mathcal S_f(z)\,\mathcal C(z)-z^N\mathcal D(z)$;
--   2. for every $a\in\mathcal Z_\alpha\setminus\mathcal Z_{\rm in}$, $(z-a)^{m_a}$ divides $\mathcal S_f(z)$,
--
--   where $m_a$ is the multiplicity of $a$ as a root of $P$. Then
--   $$\langle f,v_{\mathcal Z_\alpha}\rangle=y_{\mathcal Z_{\rm in},N}.$$
--
--   In the proof of Lemma 8.1 this is the exact identity of Step 2: a test whose generating function agrees with $\nu^{N}\mathcal D/\mathcal C$ at the inner roots and vanishes at the outer-zone roots pairs with the near component of the retained recurrence to give the inner component of $y$ at $N=\bar n+j$; it leads to (8.6).
--
--   **Formalization Note.** Components are `seqComponent`; the filter is a `FilterData` structure.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, Step 2 of the proof of Lemma 8.1 (the identity before (8.6)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCountPairing.lean#L110-L192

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

theorem pairing_inner_component (F : FilterData C W η) {f : ℂ[X]} {N : ℕ} {Zin Zα : Finset ℂ}
    (hZin : Zin ⊆ Zα) (hZα : Zα ⊆ F.retained)
    (h1 : ∀ a ∈ Zin, (X - Polynomial.C a) ^ C.Pc.rootMultiplicity a ∣
      testGF n f * F.Cf - X ^ N * F.Df)
    (h2 : ∀ a ∈ Zα, a ∉ Zin → (X - Polynomial.C a) ^ C.Pc.rootMultiplicity a ∣ testGF n f) :
    testPairing n f (seqComponent F.Pret Zα F.v) = seqComponent C.Pc Zin C.yc N := by sorry

end SymBoolFunc
